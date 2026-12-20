open Libsail
open Ast
open Ast_util
module G = Graded
open Library_terms
open Context

type callee = {
  graded_name : string;
  kept : bool list;
  generic : bool list;
  kinds : kind option list;
  result_kind : kind;
  effectful : bool;
  open_result : bool;
  formals : typ list;
  formal_result : typ;
  changes : (kid * nexp) list;
  width_parameters : kid list;
  recursive_widths : kid list;
}

let callees : (string, callee) Hashtbl.t = Hashtbl.create 4096

let equality_requirements : (string, kid list) Hashtbl.t = Hashtbl.create 32

(* Positions in emitted calls whose word carrier is independent of the
   other arguments and the result. *)
let independent_word_inputs : (string, int list) Hashtbl.t = Hashtbl.create 8

(* The names of the model's functions and constants whose standing the
   translation of a declaration has consulted since [reset_consulted]:
   whether each is translated, tests the implementation's features or has
   an instance at a width, and whether a constant was refused. *)
let consulted : (string, unit) Hashtbl.t = Hashtbl.create 64

let consult name = Hashtbl.replace consulted name ()

let reset_consulted () = Hashtbl.reset consulted

let consulted_names () = Hashtbl.fold (fun name () all -> name :: all) consulted []

let defined : (string, unit) Hashtbl.t = Hashtbl.create 4096

(* Source bodies eligible for conservative, checked call-site inlining. *)
let inline_bodies : (string, id list * Type_check.tannot exp) Hashtbl.t = Hashtbl.create 256
let inline_active : (string, unit) Hashtbl.t = Hashtbl.create 16

(* User-declared externals have no emitted definition unless handled as a primitive. *)
let unimplemented_externals : (string, unit) Hashtbl.t = Hashtbl.create 32

(* A declared external may use an intrinsic only when the binding table
   approves its Sail name, signature and selected backend's symbol. *)
let approved_externals : (string, unit) Hashtbl.t = Hashtbl.create 32

let word_choice_externals : (string, unit) Hashtbl.t = Hashtbl.create 2

(* Retained Sail-library function bodies, whose erased arguments must already
   have been evaluated in the source. *)
let retained_library_functions : (string, unit) Hashtbl.t = Hashtbl.create 32

(* Explicitly selected, signature-checked sequential Lem diagnostics. *)
let lem_diagnostic_externals : (string, unit) Hashtbl.t = Hashtbl.create 2

let experimental_extensions = ref None

let ocaml_rational_square_root = ref false
let lem_integer_slices = ref false
let ocaml_hex_input = ref false
let source_root = ref None

(* Saved ASTs have their own handle table. Its numeric handles can overlap
   with unrelated files in the invocation that loads the snapshot. *)
let saved_source_files = ref None

let rec source_range = function
  | Parse_ast.Range (start, stop) -> Some (start, stop)
  | Parse_ast.Generated inner | Parse_ast.Unique (_, inner) | Parse_ast.Hint (_, _, inner) -> source_range inner
  | Parse_ast.Unknown -> None

let source_files files =
  saved_source_files := Option.map (fun files ->
    let table = Hashtbl.create (List.length files) in
    List.iter (fun (handle, path) ->
      if not (Filename.is_relative path) then
        Hashtbl.replace table handle (path, lazy (In_channel.with_open_bin path In_channel.input_all))) files;
    table) files

(* Functions of Sail's own library, outside every model, that the
   translator gives a meaning of its own: the string operations, by their
   Lem bindings, and the integer divisions, which round and treat a zero
   divisor by their library's convention, by their bindings or, for
   [fdiv_int] and [fmod_int], their Sail definitions. *)
let library_primitives =
  ["string_length"; "string_take"; "string_drop"; "ediv_int"; "emod_int"; "fdiv_int"; "fmod_int"]

let implements_external name =
  Hashtbl.mem approved_externals name
  && (match name with
      | "sqrt" -> !ocaml_rational_square_root
      | "parse_hex_bits" | "valid_hex_bits" -> !ocaml_hex_input
      | _ -> true)

type instance = Invariant | Instance of string | Refused of string

type instance_kind = Holding | Runtime_bitvector

type instance_key = string * instance_kind * string list

let instance_requests : (instance_key, unit) Hashtbl.t = Hashtbl.create 64

let instances : (instance_key, instance) Hashtbl.t = Hashtbl.create 64

let instance_role = function Holding -> "bounded" | Runtime_bitvector -> "bitvector"

let instance_name kind graded_name parameters selected =
  let positions = List.map (fun name ->
    match List.find_index (fun kid -> string_of_kid kid = name) parameters with
    | Some position -> string_of_int (position + 1)
    | None -> unsupported "a bounded call of %s on an undeclared width %s" graded_name name) selected in
  let suffix = match positions with ["1"] -> "" | _ -> "_" ^ String.concat "_" positions in
  graded_name ^ "_" ^ instance_role kind ^ suffix

let instance_key (sail, kind, kids) = String.concat " " (sail :: instance_role kind :: kids)

let events : (string, typ) Hashtbl.t = Hashtbl.create 16
let boolean_queries = ref []
let unsupported_events : (string, string) Hashtbl.t = Hashtbl.create 16
let memory_outcomes : (string, unit) Hashtbl.t = Hashtbl.create 2
let memory_v2 = ref false
let unsupported_memory_outcomes : (string, unit) Hashtbl.t = Hashtbl.create 2




let registers : (string, string) Hashtbl.t = Hashtbl.create 2048

let register_owners : (string, string) Hashtbl.t = Hashtbl.create 2048

let use_state_references term =
  if Option.is_some !Types.state_core then
    G.iter_references
      ~name:(fun name -> Option.iter Library_terms.require (Hashtbl.find_opt register_owners name))
      ~ascription:(fun typ ->
        if String.starts_with ~prefix:"machine " typ || String.starts_with ~prefix:"partial_machine " typ then
          Types.use_state_core ()) term

(* Constants omitted from the generated theory must not survive as names in
   later constants or functions. *)
let refused_constants : (string, string) Hashtbl.t = Hashtbl.create 128
let constant_widths : (string, nexp * kind) Hashtbl.t = Hashtbl.create 128

let constant_constructors : (string, string) Hashtbl.t = Hashtbl.create 16

let reset_constants () =
  Hashtbl.reset refused_constants;
  Hashtbl.reset constant_widths;
  Hashtbl.reset constant_constructors

let refuse_constant name reason =
  Hashtbl.remove constant_constructors name;
  Hashtbl.replace refused_constants name reason

let note_constant_constructor id typ = function
  | G.Name constructor when Naming.is_constructor constructor && Types.equality_roles typ = None ->
      Hashtbl.replace constant_constructors (string_of_id id) constructor
  | _ -> ()

let note_constant_width env id kind =
  try
    match Type_check.Env.lookup_id id env with
    | Local (Immutable, typ) ->
        Option.iter (fun index -> Hashtbl.replace constant_widths (string_of_id id) (index, kind))
          (Type_check.destruct_atom_nexp env typ)
    | _ -> ()
  with Type_error.Type_error _ -> ()

let constant_name name =
  consult name;
  match Hashtbl.find_opt refused_constants name with
  | Some reason -> unsupported "constant %s, whose declaration was not translated: %s" name reason
  | None -> Naming.definition name

(* Whether a term's word type is fixed only by its context: the
   operations that change a word's width, the words written as 0, and an
   operation whose result has the type of its operands when theirs are
   fixed only by the context, as [x[N - 1 : 1] XOR resize x]. *)
let rec ambiguous = function
  | G.Apply (G.Library ("resize" | "signed_resize" | "from_natural" | "of_int"
                       | "slice" | "repeat_digits" | "lem integer slice"), _) -> true
  | G.Subrange _ -> true
  | G.Literal text -> text <> "()" && text <> "True" && text <> "False"
  | G.Prefix (symbol, _, operand) when symbol = Library.name "word not" -> ambiguous operand
  | G.Infix (op, l, r) when List.mem op [G.bit_and; G.bit_or; G.bit_xor; G.plus; G.minus] -> ambiguous l && ambiguous r
  | G.Infix (op, l, _) when List.mem op [G.shift_left; G.shift_right] -> ambiguous l
  | G.If (_, yes, no) -> ambiguous yes || ambiguous no
  | G.Case (_, arms) -> List.exists (fun (_, arm) -> ambiguous arm) arms
  | G.Let (_, _, body) -> ambiguous body
  | _ -> false

(* Whether the uses of [name] leave its width open. Slices and extensions
   have a result width independent of their operand's width. Equality
   requires matching widths but may leave their common width open. *)
let rec open_word_width name term =
  let go = open_word_width name in
  let rec binds = function
    | G.Variable x -> x = name
    | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern -> false
    | G.List_cons_pattern (head, tail) -> binds head || binds tail
    | G.Tuple_pattern parts | G.Constructor_pattern (_, parts) | G.Alternatives parts -> List.exists binds parts in
  match term with
  | G.Subrange (G.Name x, a, b) when x = name -> go a && go b
  | G.Bit_read (G.Name x, a) when x = name -> go a
  | G.Apply (G.Library ("resize" | "signed_resize"), [G.Name x]) when x = name -> true
  | G.Apply (G.Name callee, arguments) when Hashtbl.mem independent_word_inputs callee ->
      let positions = Hashtbl.find independent_word_inputs callee in
      List.for_all Fun.id (List.mapi (fun index argument ->
        (argument = G.Name name && List.mem index positions) || go argument) arguments)
  | G.Infix (op, G.Name x, operand)
    when x = name && (op = G.equal || op = G.unequal) && ambiguous operand -> go operand
  | G.Infix (op, operand, G.Name x)
    when x = name && (op = G.equal || op = G.unequal) && ambiguous operand -> go operand
  | G.Name x -> x <> name
  | G.Library _ | G.Literal _ -> true
  | G.Apply (f, arguments) -> List.for_all go (f :: arguments)
  | G.Infix (_, l, r) | G.Sequence (l, r) -> go l && go r
  | G.Prefix (_, _, t) | G.Ascription (t, _) -> go t
  | G.Tuple parts | G.List parts -> List.for_all go parts
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> go a && go b && go c
  | G.Bit_read (a, b) -> go a && go b
  | G.Subrange_update (a, b, c, d) -> List.for_all go [a; b; c; d]
  | G.Interval (low, high, _) -> go low && go high
  | G.Let (p, v, body) | G.Bind (p, v, body) -> go v && (binds p || go body)
  | G.Case (scrutinee, arms) -> go scrutinee && List.for_all (fun (p, body) -> binds p || go body) arms
  | G.Lambda (parameters, body) -> List.exists binds parameters || go body

(* A constructor of one of Sail's library types that the Graded library
   provides, as [Some] is [Just], or a constructor of the model. *)
let constructor_name sail =
  let role = "sail constructor " ^ sail in
  if Library.has role then (use role; Library.name role) else Naming.constructor_of sail

let constructor_pattern sail arguments =
  List.fold_left (fun inner group -> G.Constructor_pattern (group, [inner]))
    (G.Constructor_pattern (constructor_name sail, arguments)) (Types.constructor_path sail)

(* A term with the truth value a branch knows for a test written where the
   test is, except under a binder of a name the test uses. *)
let assume test truth term =
  let rec names = function
    | G.Name x -> [x]
    | G.Library _ | G.Literal _ -> []
    | G.Apply (f, arguments) -> names f @ List.concat_map names arguments
    | G.Infix (_, l, r) | G.Sequence (l, r) -> names l @ names r
    | G.Prefix (_, _, t) | G.Ascription (t, _) -> names t
    | G.Tuple parts | G.List parts -> List.concat_map names parts
    | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> names a @ names b @ names c
    | G.Bit_read (a, b) -> names a @ names b
    | G.Subrange_update (a, b, c, d) -> names a @ names b @ names c @ names d
    | G.Interval (low, high, _) -> names low @ names high
    | G.Let (_, v, body) | G.Bind (_, v, body) -> names v @ names body
    | G.Case (s, arms) -> names s @ List.concat_map (fun (_, body) -> names body) arms
    | G.Lambda (_, body) -> names body in
  let used = names test in
  let rec bound = function
    | G.Variable x -> List.mem x used
    | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern -> false
    | G.List_cons_pattern (head, tail) -> bound head || bound tail
    | G.Tuple_pattern parts | G.Constructor_pattern (_, parts) | G.Alternatives parts -> List.exists bound parts in
  let value = G.Name (if truth then "True" else "False") in
  let rec go term =
    if term = test then value
    else
      match term with
      | G.Name _ | G.Library _ | G.Literal _ -> term
      | G.Apply (f, arguments) -> G.Apply (go f, List.map go arguments)
      | G.Infix (op, l, r) -> G.Infix (op, go l, go r)
      | G.Sequence (l, r) -> G.Sequence (go l, go r)
      | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, go t)
      | G.Ascription (t, typ) -> G.Ascription (go t, typ)
      | G.Tuple parts -> G.Tuple (List.map go parts)
      | G.List parts -> G.List (List.map go parts)
      | G.If (a, b, c) -> G.If (go a, go b, go c)
      | G.Subrange (a, b, c) -> G.Subrange (go a, go b, go c)
      | G.Subrange_update (a, b, c, d) -> G.Subrange_update (go a, go b, go c, go d)
      | G.Bit_read (a, b) -> G.Bit_read (go a, go b)
      | G.Bit_update (a, b, c) -> G.Bit_update (go a, go b, go c)
      | G.Update (a, b, c) -> G.Update (go a, go b, go c)
      | G.Interval (low, high, closed) -> G.Interval (go low, go high, closed)
      | G.Let (p, v, body) -> G.Let (p, go v, if bound p then body else go body)
      | G.Bind (p, v, body) -> G.Bind (p, go v, if bound p then body else go body)
      | G.Case (s, arms) -> G.Case (go s, List.map (fun (p, body) -> (p, if bound p then body else go body)) arms)
      | G.Lambda (parameters, body) -> if List.exists bound parameters then term else G.Lambda (parameters, go body) in
  go term

(* The test of a one-digit word against the other digit, which holds
   exactly when the given test fails. *)
let other_digit = function
  | G.Infix (op, x, G.Literal "1") when op.G.symbol = G.equal.G.symbol -> Some (G.Infix (op, x, G.Literal "0"))
  | G.Infix (op, x, G.Literal "0") when op.G.symbol = G.equal.G.symbol -> Some (G.Infix (op, x, G.Literal "1"))
  | _ -> None

(* A truth value as a one-digit word, and back. *)
let as_word term = library "boolean_word" [term]

let as_boolean term = library "word_boolean" [term]

let equal left right = infix "equal" G.equal left right

let word_equal left right = infix "word equal" G.equal left right

let boolean_equal left right = infix "boolean equal" G.equal left right

let unequal left right = infix "unequal" G.unequal left right

(* The role of an arithmetic operator or comparison of naturals or
   integers. *)
let arithmetic_role kind (op : G.operator) =
  let operation =
    if op = G.plus then "plus" else if op = G.minus then "minus" else if op = G.times then "times"
    else if op = G.equal then "equal" else if op = G.unequal then "unequal"
    else if op = G.less then "less" else if op = G.less_equal then "less_equal"
    else failwith (Printf.sprintf "no arithmetic role for %s" op.G.symbol) in
  (match kind with Natural -> "natural " | Integer -> "integer ") ^ operation

(* An exponent can be fixed independently of the carrier of the power. *)
let rec open_numeric_carrier ?(power_base_only = false) term =
  let is_open = open_numeric_carrier ~power_base_only in
  match term with
  | G.Literal _ -> true
  | G.Prefix ("-", _, operand) -> is_open operand
  | G.Infix (op, base, exponent) when op = G.power -> is_open base && (power_base_only || is_open exponent)
  | G.Infix (op, a, b) when List.mem op [G.plus; G.minus; G.times] ->
      is_open a && is_open b
  | _ -> false

let numeric_comparison op left right =
  let kind = if snd left = Natural && snd right = Natural then Natural else Integer in
  let left = coerce kind left and right = coerce kind right in
  (* The Boolean result cannot fix the carrier of overloaded arithmetic. *)
  let left = if open_numeric_carrier left && open_numeric_carrier right then
      G.Ascription (left, if kind = Natural then "ℕ" else Types.library "integer")
    else left in
  infix (arithmetic_role kind op) op left right

(* Count the free uses that only test a numeral. These give no carrier
   for the scrutinee when the literal patterns are elaborated. *)
let rec literal_case_uses name term =
  let count = literal_case_uses name in
  let under p body = if List.mem name (Simplify.pattern_names p) then 0 else count body in
  let rec literal = function
    | G.Literal_pattern _ -> true
    | G.Alternatives alternatives -> List.exists literal alternatives
    | _ -> false in
  match term with
  | G.Case (subject, arms) ->
      let tested = match subject with
        | G.Name subject when subject = name && List.exists (fun (p, _) -> literal p) arms -> 1
        | _ -> count subject in
      List.fold_left (fun n (p, body) -> n + under p body) tested arms
  | G.Let (p, value, body) | G.Bind (p, value, body) -> count value + under p body
  | G.Lambda (ps, body) -> under (G.Tuple_pattern ps) body
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> count a + count b + count c
  | G.Subrange_update (a, b, c, d) -> count a + count b + count c + count d
  | G.Infix (_, a, b) | G.Sequence (a, b) | G.Bit_read (a, b) | G.Interval (a, b, _) -> count a + count b
  | G.Apply (f, args) -> List.fold_left (fun n arg -> n + count arg) (count f) args
  | G.Tuple parts | G.List parts -> List.fold_left (fun n part -> n + count part) 0 parts
  | G.Prefix (_, _, operand) | G.Ascription (operand, _) -> count operand
  | G.Name _ | G.Library _ | G.Literal _ -> 0

(* The complement of a word. *)
let word_not term = use "word not"; G.Prefix (Library.name "word not", 10, term)

(* Effects and types. *)

(* Whether Sail's effect inference finds a function pure, as the plugin
   reads it from the model's side-effect information. *)
let sail_pure : (id -> bool) ref = ref (fun _ -> false)

(* Functions inferred pure from their rewritten bodies. *)
let made_pure : (string, unit) Hashtbl.t = Hashtbl.create 1024

let partial_functions : (string, unit) Hashtbl.t = Hashtbl.create 8

let partial_function name = Hashtbl.mem partial_functions name

(* Definitions retained from the model take precedence over same-spelled
   library primitives. *)
let model_owned f =
  let name = string_of_id f in
  Hashtbl.mem defined name

let direct_call f =
  let name = string_of_id f in
  model_owned f ||
  (Hashtbl.mem unimplemented_externals name && not (Hashtbl.mem approved_externals name)
   && not (Hashtbl.mem events name) && not (Hashtbl.mem unsupported_events name)
   && not (Hashtbl.mem memory_outcomes name) && not (Hashtbl.mem unsupported_memory_outcomes name))

let pure_function f =
  let name = string_of_id f in
  not (partial_function name) && (Hashtbl.mem made_pure name || !sail_pure f)

(* The number that an expression of a numeric type is, in the branch being
   translated, when its type names only widths that the branch fixes to
   numerals: the values of a parameter that the translation tests one at a
   time, or of an existential width split into its values. *)
let width_value exp =
  match Type_check.destruct_atom_nexp (Type_check.env_of exp) (Type_check.typ_of exp) with
  | Some n -> Types.branch_constant n
  | None -> None

(* Whether an expression has an effect of its own after purity inference. *)
let rec effectful (E_aux (aux, _) as exp) =
  Ast_util.effectful (Type_check.effect_of exp)
  &&
  let any = List.exists effectful in
  let field_values = List.map (fun (FE_aux (FE_fexp (_, e), _)) -> e) in
  let arm (Pat_aux (aux, _)) = match aux with Pat_exp (_, e) -> effectful e | Pat_when (_, g, e) -> effectful g || effectful e in
  match aux with
  | E_app (f, arguments) -> any arguments || not (pure_function f)
  | E_typ (_, e) | E_field (e, _) | E_internal_return e | E_internal_assume (_, e) -> effectful e
  | E_block es | E_tuple es | E_vector es | E_list es -> any es
  | E_if (a, b, c) -> any [a; b; c]
  | E_cons (a, b) | E_vector_append (a, b) | E_let (_, a, b) | E_internal_plet (_, a, b) | E_var (_, a, b) -> any [a; b]
  | E_struct (_, fields) -> any (field_values fields)
  | E_struct_update (e, fields) -> any (e :: field_values fields)
  | E_match (e, arms) -> effectful e || List.exists arm arms
  | _ -> true

(* Whether an expression returns early from its function: the rewrites
   leave a [return] that does not end the body as a call of
   [early_return]. *)
let rec returns_early (E_aux (aux, _)) =
  let any = List.exists returns_early in
  match aux with
  | E_app (f, arguments) -> (not (direct_call f) && string_of_id f = "early_return") || any arguments
  | E_typ (_, e) | E_field (e, _) | E_internal_return e | E_internal_assume (_, e) -> returns_early e
  | E_block es | E_tuple es | E_vector es | E_list es -> any es
  | E_if (a, b, c) -> any [a; b; c]
  | E_cons (a, b) | E_vector_append (a, b) | E_let (_, a, b) | E_internal_plet (_, a, b) | E_var (_, a, b) -> any [a; b]
  | E_match (e, arms) | E_try (e, arms) ->
      returns_early e
      || List.exists (fun (Pat_aux (a, _)) -> match a with Pat_exp (_, e) -> returns_early e | Pat_when (_, g, e) -> any [g; e]) arms
  | _ -> false

(* Whether a test of numbers is true, false or undecided in the branch being
   translated: a literal, the comparison of two numbers without effects that
   the branch fixes, or the conjunction, disjunction or negation of tests.
   A conjunction whose first operand is false is false, and a disjunction
   whose first operand is true is true, since the second is never
   evaluated; one whose second operand decides it is decided only when the
   first, which still runs, has no effect, such as raising an exception,
   that the decision would drop. *)
let rec decided (E_aux (aux, _)) =
  let discardable expression = not (effectful expression || returns_early expression) in
  let compared holds l r =
    match (width_value l, width_value r) with
    | Some a, Some b when discardable l && discardable r -> Some (holds (Big_int.compare a b))
    | _ -> None in
  match aux with
  | E_lit (L_aux (L_true, _)) -> Some true
  | E_lit (L_aux (L_false, _)) -> Some false
  | E_typ (_, inner) | E_internal_return inner -> decided inner
  | (E_let (bound, rhs, inner) | E_internal_plet (bound, rhs, inner))
    when Option.fold ~none:false ~some:(fun id -> not (Type_check.is_enum_member id (Type_check.env_of rhs))) (bound_id bound)
         && discardable rhs -> decided inner
  | E_app (f, [l; r]) when not (direct_call f) ->
      (match string_of_id f with
       | "eq_int" -> compared (fun c -> c = 0) l r
       | "neq_int" -> compared (fun c -> c <> 0) l r
       | "lt_int" -> compared (fun c -> c < 0) l r
       | "lteq_int" -> compared (fun c -> c <= 0) l r
       | "gt_int" -> compared (fun c -> c > 0) l r
       | "gteq_int" -> compared (fun c -> c >= 0) l r
       | "and_bool" ->
           (match (decided l, decided r) with
            | Some false, _ -> Some false
            | _, Some false when discardable l -> Some false
            | Some true, Some true -> Some true
            | _ -> None)
       | "or_bool" ->
           (match (decided l, decided r) with
            | Some true, _ -> Some true
            | _, Some true when discardable l -> Some true
            | Some false, Some false -> Some false
            | _ -> None)
       | _ -> None)
  | E_app (f, [inner]) when not (direct_call f) && string_of_id f = "not_bool" -> Option.map not (decided inner)
  | _ -> None

(* Whether an expression is a computation in its context: it has an
   effect, or it returns early. Sail finds the [early_return] that its
   rewrites introduce pure, so an expression whose only effect is to
   return is found pure too. *)
let stateful ctx exp = effectful exp || ((ctx.early || ctx.escaping) && returns_early exp)

(* A computation's result: in a pure body that returns early, a value
   that goes on, the right injection of the body's sum. *)
let continued ctx term = if ctx.early then library "early continue" [term] else pure term

(* Infer pure functions among [candidates] by a fixed point over their bodies. *)
let infer_purity candidates =
  List.iter (fun (name, _) -> Hashtbl.replace made_pure name ()) candidates;
  let rec settle () =
    let impure = List.filter (fun (name, body) -> Hashtbl.mem made_pure name && effectful body) candidates in
    if impure <> [] then begin
      List.iter (fun (name, _) -> Hashtbl.remove made_pure name) impure;
      settle ()
    end in
  settle ()

let typ_of = Type_check.typ_of

let env_of = Type_check.env_of

let is_boolean env typ =
  match Type_check.Env.expand_synonyms env typ with
  | Typ_aux (Typ_id id, _) | Typ_aux (Typ_app (id, _), _) -> List.mem (string_of_id id) ["bool"; "atom_bool"]
  | _ -> false

let word_width env typ = Type_check.destruct_bitvector env (Type_check.Env.expand_synonyms env typ)

(* Whether the library has an unspecified value of a type, which an UNKNOWN
   of the type names: a word, a truth value, a number, [unit] and a
   constant of an enumeration. A vector of words, which has a fixed length,
   has none. *)
let has_unspecified_value env typ =
  let typ = Type_check.Env.expand_synonyms env typ in
  is_integer env typ || is_boolean env typ
  || (match word_width env typ with Some _ -> true | None -> false | exception Type_error.Type_error _ -> false)
  || (match typ with
      | Typ_aux (Typ_id id, _) -> List.mem (string_of_id id) ["unit"; "bit"] || Type_check.Env.is_enum id env
      | _ -> false)

(* The left operand of a comparison, or the expression itself. *)
let rec comparand (E_aux (aux, _) as exp) =
  match aux with
  | E_app (_, [l; _]) -> l
  | E_typ (_, inner) -> comparand inner
  | _ -> exp

(* Whether an expression is a word whose width is bounded at run time
   ({!Types.bound_widths}). *)
let is_bounded exp =
  match word_width (env_of exp) (typ_of exp) with
  | Some n -> Types.is_bounded n
  | None -> false
  | exception Type_error.Type_error _ -> false

let is_dynamic exp =
  Types.has_dynamic_widths () &&
  (match word_width (env_of exp) (typ_of exp) with
   | Some width -> Types.is_dynamic width
   | None | (exception Type_error.Type_error _) -> false)

let contains_runtime_word width_is_runtime ~write_request exp =
  let rec contains (Typ_aux (typ, _)) =
    match typ with
    | Typ_app (id, [A_aux (A_nexp width, _)])
      when List.mem (string_of_id id) ["bits"; "bitvector"] -> width_is_runtime width
    | Typ_app (id, A_aux (A_nexp size, _) :: _)
      when write_request && string_of_id id = "Mem_write_request" -> width_is_runtime size
    | Typ_app (_, arguments) ->
        List.exists (function A_aux (A_typ typ, _) -> contains typ | _ -> false) arguments
    | Typ_tuple parts -> List.exists contains parts
    | Typ_exist (_, _, typ) -> contains typ
    | _ -> false in
  contains (Type_check.Env.expand_synonyms (env_of exp) (typ_of exp))

let contains_dynamic_word exp =
  Types.has_dynamic_widths () &&
  (try contains_runtime_word Types.is_dynamic ~write_request:true exp
   with Type_error.Type_error _ -> is_dynamic exp)

let contains_bounded_word exp =
  Types.has_runtime_widths () &&
  (try contains_runtime_word Types.is_bounded ~write_request:false exp
   with Type_error.Type_error _ -> is_bounded exp)

let ascribe exp term = if ambiguous term then G.Ascription (term, Types.typ (typ_of exp)) else term

(* The components of a destructured tuple have independent Graded types.
   A subrange does not carry its own result dimension. *)
let rec ascribe_tuple_subranges env typ term =
  match term with
  | G.Tuple terms ->
      (match Type_check.Env.expand_synonyms env typ with
       | Typ_aux (Typ_tuple types, _) when List.length types = List.length terms ->
           G.Tuple (List.map2 (ascribe_tuple_subranges env) types terms)
       | _ -> term)
  | G.Subrange _ when Option.is_some (word_width env typ) -> G.Ascription (term, Types.typ typ)
  | _ -> term

(* A real-valued binding whose operations and casts leave the carrier open.
   Sail fixes the carrier to the rationals even when both operands are
   written with polymorphic Graded operations. *)
let rec ambiguous_real = function
  | G.Literal _ | G.Apply (G.Library "to_real", [_]) -> true
  | G.Apply (G.Library "real absolute", [base])
  | G.Apply (G.Library "real power", [base; _]) | G.Prefix (_, _, base) -> ambiguous_real base
  | G.Infix (op, left, right) when List.mem op [G.plus; G.minus; G.times; G.fraction] ->
      ambiguous_real left && ambiguous_real right
  | G.If (_, yes, no) -> ambiguous_real yes && ambiguous_real no
  | G.Case (_, arms) -> List.for_all (fun (_, body) -> ambiguous_real body) arms
  | G.Let (_, _, body) -> ambiguous_real body
  | _ -> false

let ascribe_real exp term =
  if ambiguous_real term then
    match Type_check.Env.expand_synonyms (env_of exp) (typ_of exp) with
    | Typ_aux (Typ_id id, _) when string_of_id id = "real" ->
        G.Ascription (term, Types.library "real")
    | _ -> term
  else term

(* Sail can equate different word carriers under a branch's constraints.
   Products keep their structure while each refined word is resized. *)
let conform_type env wanted actual term =
  let rec conversion ~component wanted actual =
    match word_width env wanted, word_width env actual with
    | Some target, Some source when Types.is_dynamic target <> Types.is_dynamic source ->
        Some (fun term ->
          if Types.is_dynamic target then
            let word = if ambiguous term then G.Ascription (term, Types.typ actual) else term in
            library "runtime bitvector of word" [word]
          else G.Ascription (library "word of runtime bitvector" [term], Types.typ wanted))
    | Some _, Some _ when Types.typ actual <> Types.typ wanted ->
        Some (fun term ->
          if ambiguous term then term
          else
            let resized = library "resize" [term] in
            if component then G.Ascription (resized, Types.typ wanted) else resized)
    | _ ->
        match Type_check.Env.expand_synonyms env wanted, Type_check.Env.expand_synonyms env actual with
        | Typ_aux (Typ_tuple targets, _), Typ_aux (Typ_tuple sources, _)
          when List.length targets = List.length sources ->
            let parts = List.map2 (conversion ~component:true) targets sources in
            if List.for_all Option.is_none parts then None else
            Some (fun term ->
              let convert part value = Option.fold ~none:value ~some:(fun resize -> resize value) part in
              match term with
              | G.Tuple fields when List.length fields = List.length parts ->
                  G.Tuple (List.map2 convert parts fields)
              | _ ->
                  use "product pattern";
                  let names = List.mapi (fun i _ -> mark ("component_" ^ string_of_int (i + 1))) parts in
                  let pattern = G.Tuple_pattern (List.map (fun name -> G.Variable name) names) in
                  let fields = List.map2 (fun part name -> convert part (G.Name name)) parts names in
                  G.Let (pattern, term, G.Tuple fields))
        | _ -> None in
  Option.fold ~none:term ~some:(fun resize -> resize term) (conversion ~component:false wanted actual)

let conform wanted exp term = conform_type (env_of exp) wanted (typ_of exp) term

let reset_model () =
  Hashtbl.reset callees;
  Hashtbl.reset equality_requirements;
  Hashtbl.reset instance_requests;
  Hashtbl.reset instances;
  Hashtbl.reset made_pure;
  Hashtbl.reset inline_active;
  forget_variables ()

(* The bounds of a loop, which the rewrites name [loop_i_lower] and
   [loop_i_upper] for a loop over [i]; they stand for their values. *)
let is_loop_bound sail =
  String.starts_with ~prefix:"loop_" sail
  && (String.ends_with ~suffix:"_lower" sail || String.ends_with ~suffix:"_upper" sail)

let rec is_unit_pattern (P_aux (aux, _)) =
  match aux with
  | P_wild | P_lit (L_aux (L_unit, _)) -> true
  | P_typ (_, inner) -> is_unit_pattern inner
  | _ -> false

let has_annotation (P_aux (aux, _)) = match aux with P_typ _ -> true | _ -> false

let register_lens reg =
  let sail = string_of_id reg in
  match Hashtbl.find_opt registers sail with
  | Some lens -> lens
  | None -> unsupported "register %s, whose declaration was not translated" sail

let is_register env id = Type_check.Env.is_register id env

(* A name for the value a function computes: its Graded name without the
   verb of an accessor or predicate, so that [read_sp] gives [sp],
   [edscr_read] gives [edscr] and [is_in_host] gives [in_host]. *)
let result_name sail =
  consult sail;
  let name = match Hashtbl.find_opt callees sail with Some callee -> callee.graded_name | None -> Naming.definition sail in
  let strip prefix =
    if String.starts_with ~prefix name && String.length name > String.length prefix then
      Some (String.sub name (String.length prefix) (String.length name - String.length prefix))
    else None in
  let suffix = "_read" in
  let n = String.length name and k = String.length suffix in
  match List.find_map strip ["read_"; "get_"; "is_"] with
  | Some rest -> rest
  | None -> if n > k && String.sub name (n - k) k = suffix then String.sub name 0 (n - k) else name

(* The record type of a register, when it has one. *)
let register_record env reg =
  match Type_check.Env.expand_synonyms env (Type_check.Env.get_register reg env) with
  | Typ_aux (Typ_id record, _) when Type_check.Env.is_record record env -> Some (string_of_id record)
  | _ -> None

(* A name for a temporary holding the value of a register: the name of
   the register's record type, or the register's name without its
   exception level ([scr] for [SCR_EL3]). It is marked when the lens or
   another definition has it, since a write to the register in the
   temporary's scope names the lens. *)
let register_value_name env reg =
  let lens = register_lens reg in
  mark
    (match register_record env reg with
     | Some record -> Naming.local record
     | None ->
         (match String.rindex_opt lens '_' with
          | Some i when i > 0 && String.length lens - i >= 3 && String.sub lens (i + 1) 2 = "el" -> String.sub lens 0 i
          | _ -> lens))

(* The context in which a new read of a register is named. Every later use
   of the register is of the new read, so the values that earlier reads of
   it gave are no longer in use through the register, and the new read
   may take their name rather than [other_] one; a variable that still
   holds an earlier value keeps it live. *)
let rereading ctx reg = { ctx with read = List.filter (fun (sail, _) -> sail <> string_of_id reg) ctx.read }

(* The register an expression reads, when that is all it does. *)
let rec register_read (E_aux (aux, _) as exp) =
  match aux with
  | E_id reg when is_register (env_of exp) reg -> Some reg
  | E_typ (_, inner) -> register_read inner
  | _ -> None

(* The function an expression calls, when it is a call. *)
let rec callee_of (E_aux (aux, _)) =
  match aux with E_app (f, _) -> Some (string_of_id f) | E_typ (_, inner) -> callee_of inner | _ -> None

(* Rewritten expressions are immutable. Cache their free names for one
   definition, so testing many temporary binders does not repeatedly traverse
   the same decoder suffix. Physical identity avoids comparing annotations. *)
module Expression_table = Hashtbl.Make (struct
  type t = Type_check.tannot exp
  let equal a b = a == b
  let hash = Hashtbl.hash
end)
module Used_names = Set.Make (String)
let expression_uses = Expression_table.create 256
let begin_definition () =
  Hashtbl.reset independent_word_inputs;
  Expression_table.clear expression_uses;
  Control_flow.begin_definition ()

(* Whether a variable is used in an expression before being bound again. *)
let occurs name exp =
  let union = Used_names.union and empty = Used_names.empty in
  let singleton id = Used_names.singleton (string_of_id id) in
  let unions sets = List.fold_left union empty sets in
  let rec bound (P_aux (aux, _)) = match aux with
    | P_id id -> singleton id
    | P_typ (_, p) | P_var (p, _) | P_as (p, _) | P_not p -> bound p
    | P_tuple ps | P_app (_, ps) | P_vector ps | P_list ps | P_vector_concat ps | P_string_append ps ->
        unions (List.map bound ps)
    | P_or (a, b) | P_cons (a, b) -> union (bound a) (bound b)
    | P_struct (_, fields, _) -> unions (List.map (fun (_, p) -> bound p) fields)
    | P_lit _ | P_wild | P_vector_subrange _ -> empty in
  let rec go expression =
    match Expression_table.find_opt expression_uses expression with
    | Some names -> names
    | None ->
        let names = inspect expression in
        Expression_table.add expression_uses expression names;
        names
  and inspect (E_aux (aux, _)) = match aux with
    | E_id id | E_ref id -> singleton id
    | E_lit _ | E_sizeof _ | E_constraint _ | E_undef | E_internal_value _ | E_config _ -> empty
    | E_typ (_, e) | E_field (e, _) | E_return e | E_exit e | E_throw e | E_internal_return e
    | E_internal_assume (_, e) -> go e
    | E_block es | E_tuple es | E_vector es | E_list es | E_app (_, es) -> unions (List.map go es)
    | E_if (a, b, c) -> unions [go a; go b; go c]
    | E_loop (_, _, a, b) | E_cons (a, b) | E_vector_append (a, b) | E_assert (a, b) -> union (go a) (go b)
    | E_for (_, a, b, c, _, d) -> unions [go a; go b; go c; go d]
    | E_struct (_, fs) -> unions (List.map field fs)
    | E_struct_update (e, fs) -> unions (go e :: List.map field fs)
    | E_match (e, arms) | E_try (e, arms) -> unions (go e :: List.map arm arms)
    | E_let (p, v, body) | E_internal_plet (p, v, body) ->
        union (go v) (Used_names.diff (go body) (bound p))
    | E_assign (LE_aux (LE_id id, _), e) -> union (singleton id) (go e)
    | E_assign (_, e) -> go e
    | E_var (_, v, body) -> union (go v) (go body)
  and field (FE_aux (FE_fexp (_, e), _)) = go e
  and arm (Pat_aux (aux, _)) = match aux with
    | Pat_exp (p, e) -> Used_names.diff (go e) (bound p)
    | Pat_when (p, g, e) -> Used_names.diff (union (go g) (go e)) (bound p) in
  Used_names.mem name (go exp)

(* The terms a new name must not hide: those of the variables that [uses],
   the Sail expressions in the name's scope, still use, and the register
   values, vector entries and widths the context names, each with what it
   stands for and whether it is still in use. Whether a variable is still
   used is found only for a variable whose term the name would hide, since
   [uses] may be the whole rest of a long block: asking it of every
   variable at every statement would read the rest of the block once for
   each statement. *)
let live ctx ~uses =
  List.map (fun (sail, l) -> (sail, l.term, lazy (List.exists (occurs sail) uses))) ctx.locals
  @ List.map (fun (sail, t) -> (sail, t, lazy true))
      (ctx.read @ List.map (fun (_, t) -> ("a vector entry", t)) ctx.entries
       @ List.map (fun (sail, n) -> (sail, G.Name n)) ctx.pinned)

(* Whether a name would hide a term still in use. *)
let hides_live live name = List.exists (fun (_, t, used) -> hides name t && Lazy.force used) live

let prepositions = ["in"; "on"; "at"; "of"; "to"; "for"; "from"; "by"; "with"]

(* A name for a truth value that a function or register whose own name is
   a definition's gives, or that a conjunction or disjunction gives: the
   shortest run of the name's last words that does not begin after a
   preposition ([holds] for [condition_holds], [in_flight] for
   [spe_sample_in_flight]) and that no definition or keyword has and that
   would hide no variable [uses] still uses; otherwise [condition], or
   [test] when that would hide one. *)
let truth_name ctx ~uses source =
  let live = live ctx ~uses in
  let taken name = Naming.global name || Naming.reserved name || hides_live live name in
  let candidates =
    match source with
    | None -> []
    | Some name ->
        let words = Array.of_list (String.split_on_char '_' name) in
        let n = Array.length words in
        List.filter_map (fun k ->
          if n - k - 1 >= 0 && List.mem words.(n - k - 1) prepositions then None
          else Some (String.concat "_" (Array.to_list (Array.sub words (n - k) k))))
          (List.init (n - 1) (fun i -> i + 1)) in
  let numbered = List.concat_map (fun index -> List.map (fun base -> base ^ "_" ^ string_of_int index) ["condition"; "test"]) (List.init 8 (fun i -> i + 2)) in
  match List.find_opt (fun name -> not (taken name)) (candidates @ ["condition"; "test"] @ numbered) with
  | Some name -> name
  | None -> unsupported "a name for a test in the scope of variables named condition and test still in use"

(* A name for the result of a computation that Sail leaves unnamed: the
   name of what it computes, or for a truth value whose own name a
   definition has, a name derived from it. *)
let computed_name ctx ~uses rhs =
  match callee_of rhs with
  | Some ("and_bool" | "or_bool" | "not_bool") | None -> truth_name ctx ~uses None
  | Some f ->
      let name = result_name f in
      if Naming.global name && is_boolean (env_of rhs) (typ_of rhs) then truth_name ctx ~uses (Some name) else mark name

(* A Boolean that Sail computes: a conjunction of tests that only read
   registers, which is a value once they are read; Sail's lazy [&] and [|], which evaluate
   their right operand only when they must; a test after a computation
   whose result it uses; or another computation. *)
type test =
  | Plain of Type_check.tannot exp list
  | Both of test * test
  | Either of test * test
  | Negate of test
  | After of Type_check.tannot pat * Type_check.tannot exp * test
  | Other of Type_check.tannot exp

let rec read_only exp =
  (not (effectful exp))
  ||
  match exp with
  | E_aux ((E_typ (_, inner) | E_internal_return inner), _) -> read_only inner
  | E_aux (E_internal_plet (bound, rhs, body), _) ->
      register_read rhs <> None && bound_id bound <> None && read_only body
  | E_aux (E_app (f, arguments), _) when not (direct_call f) && List.mem (string_of_id f) ["and_bool"; "or_bool"; "not_bool"] ->
      List.for_all read_only arguments
  | _ -> false

(* A temporary of the translator's own, named as the rewrites name theirs
   so that it is renamed in the same way. *)
let fresh_temporary =
  let count = ref 0 in
  fun () -> incr count; mk_id (Printf.sprintf "test#%d" !count)

(* [a & (b & c)] for [(a & b) & c], and the same for [|]: each is
   associative. Split the lazy operators before grouping read-only tests,
   since a register read on the right is conditional. *)
let rec test_of exp =
  if not (effectful exp) then Plain [exp] else match exp with
    | E_aux ((E_typ (_, inner) | E_internal_return inner), _) -> test_of inner
    | E_aux (E_app (f, [l; r]), _) when not (direct_call f) && string_of_id f = "and_bool" -> conjoin (test_of l) (test_of r)
    | E_aux (E_app (f, [l; r]), _) when not (direct_call f) && string_of_id f = "or_bool" -> disjoin (test_of l) (test_of r)
    | E_aux (E_app (f, [inner]), _) when not (direct_call f) && string_of_id f = "not_bool" && effectful inner -> Negate (test_of inner)
    | E_aux (E_internal_plet (bound, rhs, body), _) when bound_id bound <> None -> After (bound, rhs, test_of body)
    | _ when read_only exp -> Plain [exp]
    | E_aux (E_app (f, _), annot) when direct_call f || not (List.mem (string_of_id f) ["and_bool"; "or_bool"; "not_bool"; "assert"]) ->
        (* A call whose result is the test, which a temporary of its own
           holds. *)
        let temp = fresh_temporary () in
        After (P_aux (P_id temp, annot), exp, Plain [E_aux (E_id temp, annot)])
    | E_aux (E_app (f, [(E_aux (E_app (g, _), inner_annot) as call)]), annot)
      when not (direct_call f) && string_of_id f = "not_bool" && (direct_call g || not (List.mem (string_of_id g) ["and_bool"; "or_bool"; "not_bool"])) ->
        let temp = fresh_temporary () in
        After (P_aux (P_id temp, inner_annot), call, Plain [E_aux (E_app (f, [E_aux (E_id temp, inner_annot)]), annot)])
    | _ -> Other exp

(* The computation a test begins with comes before the whole
   conjunction. Combine tests only when neither has a computation. *)
and conjoin l r =
  match (l, r) with
  | Both (a, b), _ -> conjoin a (conjoin b r)
  | After (bound, rhs, t), _ -> After (bound, rhs, conjoin t r)
  | Plain a, Plain b when List.for_all (fun exp -> not (effectful exp)) (a @ b) -> Plain (a @ b)
  | Plain a, Both (Plain b, rest) when List.for_all (fun exp -> not (effectful exp)) (a @ b) -> Both (Plain (a @ b), rest)
  | _ -> Both (l, r)

and disjoin l r = match l with Either (a, b) -> Either (a, disjoin b r) | _ -> Either (l, r)

(* The registers that a test which only reads registers reads, with the
   temporaries it reads them into, in order. *)
let rec reads exp acc =
  match exp with
  | E_aux (E_internal_plet (bound, rhs, body), _) when register_read rhs <> None ->
      let acc = match bound_id bound with Some temp -> (temp, Option.get (register_read rhs)) :: acc | None -> acc in
      reads body acc
  | E_aux ((E_typ (_, inner) | E_internal_return inner), _) -> reads inner acc
  | E_aux (E_app (_, arguments), _) -> List.fold_left (fun acc a -> reads a acc) acc arguments
  | _ -> acc

(* A term small enough to write twice rather than name. *)
let small = function
  | G.Name _ | G.Literal _ | G.Apply (G.Library "pure", [G.Name _ | G.Literal _]) -> true
  | _ -> false

(* Patterns. *)

(* A constructor is nullary only when its declared payload is [unit]. A
   polymorphic payload instantiated at [unit] still has a field. *)
let nullary_constructor env ctor =
  if not (Type_check.Env.is_union_constructor ctor env) then false
  else
    match snd (Type_check.Env.get_union_id ctor env) with
    | Typ_aux (Typ_fn ([payload], _), _) -> is_unit_typ payload
    | _ -> false

let require_constructor env ctor =
  match Type_check.Env.union_constructor_info ctor env with
  | Some (_, _, owner, _) -> Types.require_type (string_of_id owner)
  | None -> ()

let rec unit_pattern ctx (P_aux (aux, _) as whole) =
  match aux with
  | P_id id -> bind_term ctx (string_of_id id) (G.Literal "()") None
  | P_typ (_, inner) | P_var (inner, _) -> unit_pattern ctx inner
  | P_wild | P_lit (L_aux (L_unit, _)) -> ctx
  | _ -> unsupported "a unit constructor payload pattern %s" (string_of_pat whole)

(* A record field or register uses its emitted numeric representation. *)
let stored_number_kind typ = if Types.stored_as_natural typ then Natural else Integer

let register_payload exp =
  match Type_check.Env.expand_synonyms (env_of exp) (typ_of exp) with
  | Typ_aux (Typ_app (id, [A_aux (A_typ payload, _)]), _) when string_of_id id = "register" ->
      Some payload
  | _ -> None

let rec stored_shape env (Typ_aux (shape, _) as typ) =
  match shape with
  | Typ_tuple parts ->
      let parts = List.map (stored_shape env) parts in
      if List.for_all Option.is_none parts then None else Some (Components parts)
  | _ when is_integer env typ -> Some (Number (stored_number_kind typ))
  | Typ_exist (_, _, body) -> stored_shape env body
  | _ -> Option.bind (Types.alias_body typ) (stored_shape env)

let rec product_storage env (Typ_aux (shape, _) as typ) =
  match shape with
  | Typ_tuple _ -> stored_shape env typ
  | Typ_exist (_, _, body) -> product_storage env body
  | _ -> Option.bind (Types.alias_body typ) (product_storage env)

let result_shape ~computation env typ =
  if is_integer env typ then Some (Number (kind_of_typ env typ))
  else if computation && Option.is_some (word_width env typ) then Some (Word_carrier (Types.typ typ))
  else match product_storage env typ with
    | Some _ as shape -> shape
    | None -> product_storage env (Type_check.Env.expand_synonyms env typ)

(* An existential result is refined again by Sail at the call site.
   Destructuring still binds the carriers actually returned by the callee. *)
let rec expression_storage ctx (E_aux (aux, _) as exp) =
  match aux with
  | E_typ (_, inner) | E_internal_return inner -> expression_storage ctx inner
  | E_id id -> Option.bind (local_entry ctx (string_of_id id)) (fun local -> local.storage)
  | E_app (id, _) when direct_call id ->
      Option.bind (Hashtbl.find_opt callees (string_of_id id)) (fun callee ->
        product_storage (env_of exp) callee.formal_result)
  | _ -> None

(* Graded's binding notation accepts variables, wildcards and their
   tuples. Destructuring a constructor uses a case expression. *)
let rec binding_pattern = function
  | G.Variable _ | G.Wildcard -> true
  | G.Tuple_pattern parts -> List.for_all binding_pattern parts
  | _ -> false

(* Constructors store their declared payload representation, which can
   differ from the numeric refinement known at a constructor use. *)
let constructor_payload env (Typ_aux (typ, _)) ctor =
  let matches name id = string_of_id id = name in
  match string_of_id ctor, typ with
  | "Some", Typ_app (id, [A_aux (A_typ value, _)]) when matches "option" id -> Some value
  | ("Ok" | "Err" as name), Typ_app (id, [A_aux (A_typ ok, _); A_aux (A_typ error, _)])
    when matches "result" id -> Some (if name = "Ok" then ok else error)
  | _ when Type_check.Env.is_union_constructor ctor env ->
      (match snd (Type_check.Env.get_union_id ctor env) with
       | Typ_aux (Typ_fn ([payload], _), _) -> Some payload
       | _ -> None)
  | _ -> None

let constructor_storage env result ctor =
  let rec closed_shape (Typ_aux (shape, _) as typ) =
    match shape with
    | Typ_tuple parts -> Some (Components (List.map closed_shape parts))
    | _ ->
        match word_width env typ with
        | Some _ -> Some (Word_carrier (Types.typ typ))
        | None -> stored_shape env typ in
  match Types.constructor_carrier ctor with
  | Some carrier -> closed_shape carrier
  | None ->
  let payload = constructor_payload env result ctor in
  match Type_check.Env.expand_synonyms env result, payload with
  | Typ_aux (Typ_app (owner, actuals), _), Some payload when Types.is_indexed_union owner ->
      let _, spec = Type_check.Env.get_union_id ctor env in
      let formals = match spec with
        | Typ_aux (Typ_fn (_, Typ_aux (Typ_app (_, args), _)), _) -> args
        | _ -> unsupported "an indexed constructor without its result indices" in
      if List.length formals <> List.length actuals then
        unsupported "an indexed constructor with the wrong number of result parameters";
      let indices = List.fold_left2 (fun indices formal actual -> match formal, actual with
        | A_aux (A_nexp (Nexp_aux (Nexp_var kid, _)), _), A_aux (A_nexp width, _) ->
            Ast_compare.KBindings.add (Type_check.orig_kid kid) width indices
        | _ -> indices) Ast_compare.KBindings.empty formals actuals in
      let variable kid =
        match Ast_compare.KBindings.find_opt (Type_check.orig_kid kid) indices with
        | Some width when Types.is_bounded width ->
            unsupported "a runtime width in an indexed constructor payload"
        | Some width -> Types.width_text width
        | None -> unsupported "the index %s in a constructor payload" (string_of_kid kid) in
      let rec shape (Typ_aux (aux, _) as typ) =
        match aux with
        | Typ_tuple parts -> Some (Components (List.map shape parts))
        | _ ->
            match word_width env typ with
            | Some width ->
                let width = Types.formal_width ~variable width in
                let dimension = if String.contains width ' ' then "(" ^ width ^ ")" else width in
                Some (Word_carrier (Types.word_type dimension))
            | None -> stored_shape env typ in
      shape payload
  | _ -> Option.bind payload (stored_shape env)

let resize_to typ term = G.Ascription (library "resize" [term], typ)

let list_item_kind env typ =
  match Type_check.Env.expand_synonyms env typ with
  | Typ_aux (Typ_app (id, [A_aux (A_typ item, _)]), _)
    when string_of_id id = "list" && is_integer env item -> Some (stored_number_kind item)
  | _ -> None

let rec pattern ?storage ctx (P_aux (aux, annot) as whole) =
  let env = Type_check.env_of_annot annot in
  let typ = Type_check.typ_of_annot annot in
  match aux with
  | P_id id when Type_check.is_enum_member id env ->
      ignore (Types.typ typ);
      (G.Constructor_pattern (constructor_name (string_of_id id), []), ctx)
  | P_id id ->
      let sail = string_of_id id in
      (* A mutable integer variable stays an integer when the rewrites
         rebind it to a value that is a natural. *)
      let kind =
        match storage, List.assoc_opt sail ctx.locals with
        | Some (Number kind), _ -> Some kind
        | _, Some { kind = Some Integer; _ } when is_integer env typ -> Some Integer
        | _ -> if is_integer env typ then Some (kind_of_typ env typ) else None in
      let graded =
        match List.assoc_opt sail ctx.renames with
        | Some name ->
            (* A name that a variable of a different Sail name pins, as the
               width of a word, is not taken by the temporary that is
               assigned to that variable: [word_value]. *)
            let pinned candidate = List.exists (fun (other, n) -> other <> sail && hides candidate (G.Name n)) ctx.pinned in
            let rec free index =
              let candidate = name ^ "_value" ^ (if index = 1 then "" else "_" ^ string_of_int index) in
              if pinned candidate then free (index + 1) else candidate in
            if pinned name then free 1 else name
        | None ->
            if is_temporary sail && not (named_temporary sail) then unsupported "an unnamed temporary %s" sail
            else variable_name sail in
      let graded = mark graded in
      let inner = bind ?storage ctx sail graded kind in
      let inner =
        match storage, inner.locals with
        | Some (Word_carrier carrier), (name, entry) :: rest ->
            let own = Types.typ typ in
            if own = carrier then inner
            else { inner with locals = (name, { entry with term = resize_to own entry.term }) :: rest }
        | _ -> inner in
      (match Type_check.destruct_atom_nexp env typ with
       | Some (Nexp_aux (Nexp_var kid, _)) -> (G.Variable graded, with_size inner sail kid)
       | _ -> (G.Variable graded, inner))
  | P_var (inner, TP_aux (TP_var kid, _)) ->
      let p, ctx = pattern ?storage ctx inner in
      (p, match bound_id inner with Some id -> with_size ctx (string_of_id id) kid | None -> ctx)
  | P_var (inner, _) | P_typ (_, inner) -> pattern ?storage ctx inner
  | P_wild -> (G.Wildcard, ctx)
  | P_tuple parts ->
      (* A tuple pattern matches through the case analysis of products. *)
      use "product pattern";
      let parts, ctx = match storage with
        | Some (Components items) when List.length items = List.length parts ->
            patterns ~storage:items ctx parts
        | _ -> patterns ctx parts in
      (G.Tuple_pattern parts, ctx)
  | P_list parts ->
      use "list nil";
      let storage = Option.map (fun kind -> Number kind) (list_item_kind env typ) in
      let reversed, ctx = List.fold_left (fun (reversed, ctx) part ->
        let part, ctx = pattern ?storage ctx part in
        (part :: reversed, ctx)) ([], ctx) parts in
      if reversed <> [] then use (if Library.has "list cons notation" then "list cons notation" else "list cons");
      let items = List.fold_left (fun tail head -> G.List_cons_pattern (head, tail)) G.List_nil_pattern reversed in
      (items, ctx)
  | P_cons (head, tail) ->
      use (if Library.has "list cons notation" then "list cons notation" else "list cons");
      let storage = Option.map (fun kind -> Number kind) (list_item_kind env typ) in
      let head, ctx = pattern ?storage ctx head in
      let tail, ctx = pattern ctx tail in
      (G.List_cons_pattern (head, tail), ctx)
  | P_lit (L_aux (L_unit, _)) -> (G.Wildcard, ctx)
  | P_lit (L_aux (L_true, _)) -> (G.Literal_pattern "True", ctx)
  | P_lit (L_aux (L_false, _)) -> (G.Literal_pattern "False", ctx)
  | P_app (ctor, [argument]) when nullary_constructor env ctor ->
      require_constructor env ctor;
      (constructor_pattern (string_of_id ctor) [], unit_pattern ctx argument)
  | P_app (ctor, arguments) ->
      require_constructor env ctor;
      let arguments, ctx =
        match arguments, constructor_storage env typ ctor with
        | [argument], Some storage ->
            let argument, ctx = pattern ~storage ctx argument in
            [argument], ctx
        | _ -> patterns ctx arguments in
      (constructor_pattern (string_of_id ctor) arguments, ctx)
  | P_struct (SN_id id, fields, FP_no_wild) ->
      let record = string_of_id id in
      if Types.is_layout record || Types.is_memory_request_v2 record
         || Library.has ("sail type " ^ record)
         || List.mem record ["Mem_read_request"; "Mem_write_request"] then
        unsupported "a pattern of %s, whose representation is not the generated structure" record;
      ignore (Types.typ typ);
      let _, declared = Type_check.Env.get_record id env in
      let field (arguments, ctx) (field_type, name) =
        match List.find_opt (fun (field, _) -> Ast_compare.Id.compare field name = 0) fields with
        | None -> unsupported "a struct pattern missing %s" (string_of_id name)
        | Some (_, source) ->
            if Types.is_bit field_type && not (is_unit_pattern source) then
              unsupported "a struct pattern of one-digit field %s" (string_of_id name);
            let storage =
              let field_type = Option.value ~default:field_type
                (Types.record_field_type ~record (string_of_id name)) in
              stored_shape env field_type in
            let argument, ctx = pattern ?storage ctx source in
            (argument :: arguments, ctx) in
      let arguments, ctx = List.fold_left field ([], ctx) declared in
      (G.Constructor_pattern ("mk_" ^ Naming.type_name record, List.rev arguments), ctx)
  | _ -> unsupported "the pattern %s" (string_of_pat whole)

and patterns ?storage ctx parts =
  let storage = Option.value ~default:(List.map (fun _ -> None) parts) storage in
  let parts, ctx =
    List.fold_left2 (fun (done_, ctx) part storage ->
      let p, ctx = pattern ?storage ctx part in (p :: done_, ctx)) ([], ctx) parts storage in
  (List.rev parts, ctx)

(* Literals. A bit-vector literal is a numeral of the word's width,
   written in binary as Sail wrote it, so that encodings read as in the
   Arm ARM; a word of zeros is 0. *)

(* A real literal, which is a rational: its numerator over its denominator
   in lowest terms, as [1 / 2] for [0.5], and an integer, as [2] for
   [2.0], alone. *)
let real_literal value =
  let value = Util.Rational.from_rocq value in
  let magnitude = G.Literal (Z.to_string (Z.abs (Q.num value))) in
  let term =
    if Z.equal (Q.den value) Z.one then magnitude
    else infix "real divide" G.fraction magnitude (G.Literal (Z.to_string (Q.den value))) in
  if Q.sign value < 0 then G.Prefix ("-", 10, term) else term

(* A checked [__FILE__] can record an absolute checkout path. Confirm
   the original token before rewriting a string to a source path. *)
let file_literal location value =
  let contents handle =
    match !saved_source_files with
    | Some table ->
        (match Hashtbl.find_opt table handle with
         | Some (path, read) when path = value -> Some (Lazy.force read)
         | _ -> None)
    | None ->
        let source = Sail_file.to_path handle |> Sail_file.Path.to_string in
        if source = value then Some (Sail_file.contents handle) else None in
  let is_file_macro () =
    match source_range location with
    | Some (start, stop) ->
        let offset = start.Sail_file.Position.pos_cnum in
        let handle = start.Sail_file.Position.pos_fname in
        Sail_file.handle_equal handle stop.Sail_file.Position.pos_fname
        && offset >= 0 && stop.Sail_file.Position.pos_cnum - offset = 8
        && (try Option.fold ~none:false ~some:(fun text ->
              offset <= String.length text - 8 && String.sub text offset 8 = "__FILE__") (contents handle)
            with Not_found | Sys_error _ -> false)
    | None -> false in
  match !source_root with
  | Some prefix when not (Filename.is_relative value) && is_file_macro () ->
      let path =
        if String.starts_with ~prefix value then value
        else try Unix.realpath value with Unix.Unix_error _ -> value in
      if String.starts_with ~prefix path then
        String.sub path (String.length prefix) (String.length path - String.length prefix)
      else value
  | _ -> value

let literal (L_aux (lit, location)) =
  match lit with
  | L_unit -> (G.Literal "()", None)
  | L_true -> use "boolean"; (G.Name "True", None)
  | L_false -> use "boolean"; (G.Name "False", None)
  | L_num n when Big_int.greater_equal n Big_int.zero -> (natural_literal n, Some Natural)
  | L_num n ->
      use "integer negate";
      (G.Prefix ("-", 10, natural_literal (Big_int.negate n)), Some Integer)
  | L_bin digits -> (bits_literal (string_of_bin_lit ~group_separator:"" digits), None)
  | L_hex digits ->
      let text = string_of_hex_lit ~group_separator:"" ~case:Uppercase digits in
      use "word numeral";
      (G.Literal ("0x" ^ text), None)
  | L_string text when Library.has "string" ->
      use "string";
      let text = file_literal location text in
      let character c =
        match c with
        | '"' -> "\\\""
        | '\\' -> "\\\\"
        | '\n' -> "\\n"
        | '\t' -> "\\t"
        | c when Char.code c < 32 || Char.code c > 126 -> unsupported "the character %C of a string literal" c
        | c -> String.make 1 c in
      (G.Literal ("\"" ^ String.concat "" (List.map character (List.of_seq (String.to_seq text))) ^ "\""), None)
  | L_string _ -> unsupported "a string literal, which needs the string type in the binding table"
  | L_real value -> (real_literal value, None)

let is_arithmetic = function
  | "add_atom" | "add_int" | "sub_atom" | "sub_int" | "mult_atom" | "mult_int" | "negate_atom" | "neg_int"
  | "UInt" | "UInt0" | "UInt1" | "SInt" | "SInt0" | "SInt1" | "unsigned" | "signed" | "bitvector_length" | "__id"
  | "pow2" | "_shl1" | "_shl8" | "_shl32" | "_shl_int" | "_shl_int_general" | "_shr32" | "_shr_int" | "_shr_int_general"
  | "fdiv_int" | "fmod_int" | "ediv_nat" | "quot_positive_round_zero" | "emod_nat" | "rem_positive_round_zero" | "ediv_int" | "emod_int" | "abs_int_atom" | "abs_int_plain" | "set_slice_int"
  | "count_leading_zeros" | "count_trailing_zeros" | "quot_round_zero" | "rem_round_zero" | "min_int" | "max_int"
  | "vector_length" ->
      true
  | _ -> false

(* The UNKNOWN values: of the primitive types, and the [undefined_T] that
   Sail generates for each enumeration and record type [T]. A record's is
   translated as a function of the model's, which builds it field by
   field, and its calls are calls of that function. *)
let is_undefined name =
  String.length name > 10 && String.sub name 0 10 = "undefined_"

let rec irrefutable_pattern (P_aux (aux, annot)) =
  let env = Type_check.env_of_annot annot in
  match aux with
  | P_id id -> not (Type_check.is_enum_member id env)
  | P_wild | P_lit (L_aux (L_unit, _)) -> true
  | P_typ (_, inner) | P_var (inner, _) -> irrefutable_pattern inner
  | P_tuple parts -> List.for_all irrefutable_pattern parts
  | P_app (constructor, parts) ->
      Type_check.Env.is_singleton_union_constructor constructor env
      && List.for_all irrefutable_pattern parts
  | _ -> false

(* Keep the first match for an enumeration member. Sail mappings can emit
   several reverse clauses for the same member, in source priority order.
   A guarded clause cannot rule out later clauses for that member. *)
let trim_shadowed_enum_arms arms =
  let rec member (P_aux (pattern, annotation)) =
    match pattern with
    | P_id id when Type_check.is_enum_member id (Type_check.env_of_annot annotation) -> Some id
    | P_typ (_, inner) | P_var (inner, _) | P_as (inner, _) -> member inner
    | _ -> None in
  let _, kept = List.fold_left (fun (seen, kept) (Pat_aux (clause, _) as arm) ->
    let pattern, unguarded =
      match clause with Pat_exp (pattern, _) -> pattern, true | Pat_when (pattern, _, _) -> pattern, false in
    match member pattern with
    | Some id when Ast_compare.IdSet.mem id seen -> seen, kept
    | Some id when unguarded -> Ast_compare.IdSet.add id seen, arm :: kept
    | _ -> seen, arm :: kept) (Ast_compare.IdSet.empty, []) arms in
  List.rev kept

type boolean_value = Truth of bool | Boolean_tuple of boolean_value list

(* Enumerate only small products of Booleans. Erasing a singleton Boolean
   type still leaves both truth values in the generated carrier. *)
let covers_booleans env typ patterns =
  let rec values typ =
    if is_boolean env typ then Some [Truth false; Truth true] else
    match Type_check.Env.expand_synonyms env typ with
    | Typ_aux (Typ_tuple fields, _) ->
        List.fold_right (fun field rest ->
          match values field, rest with
          | Some field, Some rest when List.length field * List.length rest <= 16 ->
              Some (List.concat_map (fun item -> List.map (fun tail -> item :: tail) rest) field)
          | _ -> None) fields (Some [[]])
        |> Option.map (List.map (fun parts -> Boolean_tuple parts))
    | _ -> None in
  let rec matches value (P_aux (pattern, _) as original) =
    irrefutable_pattern original ||
    match value, pattern with
    | Truth true, P_lit (L_aux (L_true, _))
    | Truth false, P_lit (L_aux (L_false, _)) -> true
    | Boolean_tuple values, P_tuple fields ->
        List.length values = List.length fields && List.for_all2 matches values fields
    | _, (P_typ (_, nested) | P_var (nested, _) | P_as (nested, _)) -> matches value nested
    | _, P_or (left, right) -> matches value left || matches value right
    | _ -> false in
  Option.fold ~none:false
    ~some:(List.for_all (fun value -> List.exists (matches value) patterns)) (values typ)

(* A constructor's payload is covered by an irrefutable pattern or by
   exhaustive alternatives in one field, with every other field irrefutable.
   Use only structural coverage, which survives erasure of Sail refinements. *)
let constructor_arms_exhaustive env typ arms =
  let rec payload_fields = function
    | [P_aux (P_tuple fields, _)] -> fields
    | [P_aux ((P_typ (_, inner) | P_var (inner, _)), _)] -> payload_fields [inner]
    | fields -> fields in
  let rec add_pattern env constructors (P_aux (pattern, annot)) =
    let add id parts =
      Ast_compare.Bindings.update id
        (fun previous -> Some (parts :: Option.value previous ~default:[]))
        constructors in
    match pattern with
    | P_id id when Type_check.is_enum_member id (Type_check.env_of_annot annot) ->
        add id []
    | P_app (id, parts) when Type_check.Env.is_union_constructor id env ->
        add id (payload_fields parts)
    | P_typ (_, inner) | P_var (inner, _) | P_as (inner, _) ->
        add_pattern env constructors inner
    | P_or (left, right) ->
        add_pattern env (add_pattern env constructors left) right
    | _ -> constructors in
  let rec exhaustive env typ patterns =
    let covered = List.fold_left (add_pattern env) Ast_compare.Bindings.empty patterns in
    let member id =
      match Ast_compare.Bindings.find_opt id covered with
      | Some payloads -> covered_payloads payloads
      | None -> false in
    match Type_check.Env.expand_synonyms env typ with
    | Typ_aux ((Typ_id id | Typ_app (id, _)), _)
      when not (Type_check.Env.is_scattered_open id env) ->
        if Type_check.Env.is_enum id env then
          List.for_all member (Type_check.Env.get_enum id env)
        else
          (match Ast_compare.Bindings.find_opt id (Type_check.Env.get_variants env) with
           | Some (_, variants) ->
               List.for_all (fun (Tu_aux (Tu_ty_id (_, constructor), _)) -> member constructor) variants
           | None -> false)
    | _ -> false
  and covered_payloads payloads =
    if List.exists (List.for_all irrefutable_pattern) payloads then true else
    let single_field fields =
      let refutable = List.filter (fun (_, pattern) -> not (irrefutable_pattern pattern))
          (List.mapi (fun index pattern -> index, pattern) fields) in
      match refutable with
      | [field] -> Some field
      | _ -> None in
    let fields = List.filter_map single_field payloads in
    List.exists (fun (index, (P_aux (_, annot) as sample)) ->
      let alternatives = List.filter_map (fun (field, pattern) ->
        if field = index then Some pattern else None) fields in
      exhaustive (Type_check.env_of_annot annot) (Type_check.typ_of_pat sample) alternatives)
      fields in
  try
    let patterns = List.filter_map (function
      | Pat_aux (Pat_exp (pattern, _), _) -> Some pattern
      | _ -> None) arms in
    patterns <> [] && (covers_booleans env typ patterns || exhaustive env typ patterns)
  with Type_error.Type_error _ -> false

let trim_exhaustive_constructor_default scrutinee arms =
  let arms = trim_shadowed_enum_arms arms in
  match List.rev arms with
  | Pat_aux (Pat_exp (pattern, _), _) :: reversed when irrefutable_pattern pattern ->
      let previous = List.rev reversed in
      if constructor_arms_exhaustive (env_of scrutinee) (typ_of scrutinee) previous
      then previous else arms
  | _ -> arms

(* A chain of tests of one word against literals, ending in an UNKNOWN
   value, as the rewrites leave an exhaustive match on a word, has its
   last test as its otherwise branch when the literals are all the word's
   values, so that the unreachable UNKNOWN goes. *)
let complete_tests body =
  let rec strip (E_aux (aux, _) as exp) = match aux with E_typ (_, inner) -> strip inner | _ -> exp in
  let literal exp =
    match strip exp with
    | E_aux (E_lit (L_aux (L_bin digits, _)), _) -> int_of_string_opt ("0b" ^ string_of_bin_lit ~group_separator:"" digits)
    | E_aux (E_lit (L_aux (L_hex digits, _)), _) ->
        int_of_string_opt ("0x" ^ string_of_hex_lit ~group_separator:"" ~case:Uppercase digits)
    | _ -> None in
  let test exp =
    match strip exp with
    | E_aux (E_app (f, [x; l]), _) when not (direct_call f) && string_of_id f = "eq_bits" ->
        Option.map (fun n -> (x, n)) (literal l)
    | _ -> None in
  let rec unknown (E_aux (aux, _)) =
    match aux with
    | E_app (f, _) -> String.length (string_of_id f) > 10 && String.sub (string_of_id f) 0 10 = "undefined_"
    | E_undef -> true
    | E_typ (_, inner) -> unknown inner
    | _ -> false in
  (* Completion requires exactly one test per possible value. Stop at
     the word's cardinality before comparing the printed subjects. *)
  let rec chain remaining tests exp =
    match strip exp with
    | E_aux (E_if (c, _, no), _) when remaining > 0 ->
        (match test c with
         | Some t -> chain (remaining - 1) (t :: tests) no
         | None -> (remaining, tests, exp))
    | _ -> (remaining, tests, exp) in
  let complete aux annot =
    match aux with
    | E_if (c, _, _) ->
        let exp = E_aux (aux, annot) in
        let exhaustive = match test c with
          | Some (x, _) ->
              (match word_width (env_of x) (typ_of x) with
               | Some (Nexp_aux (Nexp_constant w, _))
                 when Big_int.greater_equal w Big_int.zero && Big_int.less_equal w (Big_int.of_int 16) ->
                   let remaining, tests, last = chain (1 lsl Big_int.to_int w) [] exp in
                   remaining = 0 && unknown last
                   && (let subject = string_of_exp (strip x) in
                       List.for_all (fun (x, _) -> string_of_exp (strip x) = subject) tests)
                   && List.length (List.sort_uniq compare (List.map snd tests)) = List.length tests
               | _ -> false)
          | None -> false in
        if not exhaustive then E_aux (aux, annot)
        else
          let rec rebuild (E_aux (inner, a) as exp) =
            match inner with
            | E_typ (t, e) -> E_aux (E_typ (t, rebuild e), a)
            | E_if (_, yes, no) when (match strip no with E_aux (E_if _, _) -> false | _ -> true) -> yes
            | E_if (c, yes, no) -> E_aux (E_if (c, yes, rebuild no), a)
            | _ -> exp in
          rebuild (E_aux (aux, annot))
    | _ -> E_aux (aux, annot) in
  Rewriter.fold_exp { Rewriter.id_exp_alg with Rewriter.e_aux = (fun (aux, annot) -> complete aux annot) } body

(* The kinds of value whose tests against literals are written as a case
   by literals: a string, an integer or a word. *)
type literal_kind = String_literal | Integer_literal | Word_literal

(* A chain of two or more tests of one variable against distinct literals,
   [if x == l₁ then b₁ else if x == l₂ then b₂ else d], as Sail writes a
   match on a string, an integer or a word: the variable, the kind of its
   literals, each literal as a pattern with its conditional, and the
   default. The variable is a local or parameter, never a register, so
   that testing it once in a case is testing it at each test; a word is of
   a known width of at least two digits, since a digit is a truth value. *)
let literal_chain exp =
  let rec strip (E_aux (aux, _) as exp) = match aux with E_typ (_, inner) -> strip inner | _ -> exp in
  let subject x =
    match strip x with
    | E_aux (E_id id, _) when not (is_register (env_of x) id) -> Some (string_of_id id)
    | _ -> None in
  let wide x =
    match word_width (env_of x) (typ_of x) with
    | Some (Nexp_aux (Nexp_constant w, _)) -> Big_int.greater_equal w (Big_int.of_int 2)
    | _ -> false in
  let test condition =
    match strip condition with
    | E_aux (E_app (f, [x; l]), _) when not (direct_call f) ->
        Option.bind (subject x) (fun name ->
            match string_of_id f, strip l with
            | "eq_string", E_aux (E_lit (L_aux (L_string _, _) as lit), _) -> Some (name, x, String_literal, lit)
            | "eq_int", E_aux (E_lit (L_aux (L_num _, _) as lit), _) -> Some (name, x, Integer_literal, lit)
            | "eq_bits", E_aux (E_lit (L_aux ((L_bin _ | L_hex _), _) as lit), _) when wide x ->
                Some (name, x, Word_literal, lit)
            | _ -> None)
    | _ -> None in
  let rec chain exp =
    match strip exp with
    | E_aux (E_if (condition, yes, no), _) as conditional ->
        (match test condition with
         | Some tested -> let tests, last = chain no in ((tested, conditional, yes) :: tests, last)
         | None -> ([], exp))
    | _ -> ([], exp) in
  match chain exp with
  | (((name, x, kind, _), _, _) :: _ :: _ as tests), last ->
      let same ((other, _, other_kind, _), _, _) = other = name && other_kind = kind in
      let literal ((_, _, _, L_aux (lit, _)), _, _) = lit in
      let literals = List.map literal tests in
      if List.for_all same tests && List.length (List.sort_uniq compare literals) = List.length literals then
        Some (x, kind, List.map (fun (((_, _, _, lit), conditional, yes)) -> (lit, conditional, yes)) tests, last)
      else None
  | _ -> None

(* An existential width bound by [let 'w = if c then 64 else 32]: the
   variable, its type variables, and the alternatives with their
   conditions. *)
let existential (P_aux (_, annot) as bound) rhs =
  let rec number (E_aux (aux, _)) =
    match aux with E_lit (L_aux (L_num n, _)) -> Some n | E_typ (_, inner) -> number inner | _ -> None in
  let rec branches (E_aux (aux, _) as exp) =
    match aux with
    | E_if (condition, yes, no) ->
        (match (number yes, branches no) with
         | Some n, Some (rest, last) -> Some ((condition, n) :: rest, last)
         | _ -> None)
    | E_typ (_, inner) -> branches inner
    | _ -> Option.map (fun n -> ([], n)) (number exp) in
  let rec type_variable (P_aux (aux, _)) =
    match aux with
    | P_var (_, TP_aux (TP_var kid, _)) -> Some kid
    | P_typ (_, inner) -> type_variable inner
    | _ -> None in
  let env = Type_check.env_of_annot annot in
  let from_type =
    match Type_check.destruct_atom_nexp env (Type_check.typ_of_annot annot) with
    | Some (Nexp_aux (Nexp_var kid, _)) -> Some kid
    | _ -> None in
  match (bound_id bound, branches rhs) with
  | Some id, Some ((_ :: _ as cases), last) ->
      let kids = List.filter_map Fun.id [type_variable bound; from_type] in
      if kids = [] then None else Some (string_of_id id, kids, cases, last)
  | _ -> None

let ordinals = ["third"; "fourth"; "fifth"; "sixth"; "seventh"; "eighth"; "ninth"; "tenth"]

(* A name for a temporary that Sail leaves unnamed that hides no variable
   that [uses], the Sail expressions in the temporary's scope, still use,
   nor a register value, vector entry or width the context names: [name];
   for the result of a call of a variable, [alternative], named after it,
   which comes first when [prefer]; and otherwise [other_name], then
   [third_name] and so on, followed by numbered names if these are live. *)
let fresh ctx ~uses ?alternative ?(prefer = false) name =
  let live = live ctx ~uses in
  let plain = unmarked name in
  let candidates =
    match alternative with
    | Some other -> if prefer then [other; mark plain] else [mark plain; other]
    | None -> List.map (fun prefix -> mark (prefix ^ plain)) ("" :: List.map (fun o -> o ^ "_") ("other" :: ordinals)) in
  match List.find_opt (fun n -> not (hides_live live n)) candidates with
  | Some n -> n
  | None ->
      let rec numbered index =
        let candidate = mark (plain ^ "_" ^ string_of_int index) in
        if hides_live live candidate then numbered (index + 1) else candidate in
      numbered 2

(* Names within one pattern must be distinct even when some components
   are unused by its body. *)
let fresh_pattern_name ctx body ~taken base =
  let rec choose index =
    let candidate = if index = 1 then base else base ^ "_" ^ string_of_int index in
    let name = unmarked (fresh ctx ~uses:[body] candidate) in
    if List.mem name taken then choose (index + 1) else name in
  choose 1

let numeral_pattern_names ctx pattern body =
  let binders = List.map string_of_id (Spec_analysis.bindings_from_pat pattern) in
  let is_numeral_temporary name =
    String.starts_with ~prefix:"l__" name && String.length name > 3
    && String.for_all (fun digit -> digit >= '0' && digit <= '9')
         (String.sub name 3 (String.length name - 3)) in
  let numbers, ordinary =
    List.partition (fun name -> is_numeral_temporary name && not (List.mem_assoc name ctx.renames)) binders in
  match numbers with
  | [] -> []
  | _ ->
      let taken = List.filter_map (fun name ->
        match List.assoc_opt name ctx.renames with
        | Some rename -> Some rename
        | None when not (is_temporary name) || named_temporary name -> Some (variable_name name)
        | None -> None) ordinary in
      let assign taken source =
        let name = fresh_pattern_name ctx body ~taken "matched_number" in
        name :: taken, (source, name) in
      snd (List.fold_left_map assign taken numbers)

let rec strip_returns (E_aux (aux, _) as exp) =
  match aux with E_typ (_, inner) | E_internal_return inner -> strip_returns inner | _ -> exp

(* Sail introduces binders for fallback arms and untouched components
   of guarded matches. Name them after the value supplied to the match. *)
let matched_value_names ctx scrutinee pattern body =
  let rec candidates (P_aux (aux, _)) scrutinee =
    match aux, strip_returns scrutinee with
    | P_typ (_, inner), _ | P_var (inner, _), _ -> candidates inner scrutinee
    | P_tuple patterns, E_aux (E_tuple components, _) when List.length patterns = List.length components ->
        List.concat (List.map2 candidates patterns components)
    | P_id binder, E_aux (source, _) ->
        let binder = string_of_id binder in
        if not (is_temporary binder) || named_temporary binder || List.mem_assoc binder ctx.renames then []
        else
          let name =
            match source with
            | E_id local ->
                (match List.assoc_opt (string_of_id local) ctx.locals with
                 | Some { term = G.Name name; _ } -> Some (unmarked name)
                 | _ -> None)
            | E_app (getter, [_]) ->
                Option.map (fun field -> field ^ "_value") (Types.field_accessor (string_of_id getter))
            | _ -> None in
          Option.to_list (Option.map (fun name -> binder, name) name)
    | _ -> [] in
  let taken = List.map snd ctx.renames @ List.map variable_name
      (List.filter (fun name -> not (is_temporary name) || named_temporary name)
        (List.map string_of_id (Spec_analysis.bindings_from_pat pattern))) in
  let rename taken (source, base) =
    let name = fresh_pattern_name ctx body ~taken base in
    name :: taken, (source, name) in
  snd (List.fold_left_map rename taken (candidates pattern scrutinee))

(* Formatting a zero extension only needs the target width and the
   source's unsigned value. A pure source wrapper may forward its
   parameters to the checked primitive in either order. *)
let zero_extension word =
  let primitive id =
    not (direct_call id) && List.mem (string_of_id id) ["sail_zero_extend"; "ZeroExtend"; "ZeroExtend0"] in
  let same a b = Ast_compare.Id.compare a b = 0 in
  match strip_returns word with
  | E_aux (E_app (id, [bits; count]), _) when primitive id -> Some (bits, count)
  | E_aux (E_app (id, [first; second]), _) ->
      (match Hashtbl.find_opt inline_bodies (string_of_id id) with
       | Some ([a; b], body) ->
           (match strip_returns body with
            | E_aux (E_app (extend, [E_aux (E_id bits, _); E_aux (E_id count, _)]), _)
              when primitive extend ->
                if same bits a && same count b then Some (first, second)
                else if same bits b && same count a then Some (second, first)
                else None
            | _ -> None)
       | _ -> None)
  | _ -> None

let formatted_extension (E_aux (aux, _)) =
  match aux with
  | E_app (id, [word]) when not (direct_call id) && string_of_id id = "bits_str" -> zero_extension word
  | _ -> None

(* The argument of a word-producing primitive, including a checked
   wrapper that forwards its only parameter unchanged. *)
let word_fill_argument names exp =
  let primitive id = not (direct_call id) && List.mem (string_of_id id) names in
  match strip_returns exp with
  | E_aux (E_app (id, [count]), _) when primitive id -> Some count
  | E_aux (E_app (id, [count]), _) ->
      (match Hashtbl.find_opt inline_bodies (string_of_id id) with
       | Some ([parameter], body) ->
           (match strip_returns body with
            | E_aux (E_app (fill, [E_aux (E_id arg, _)]), _)
              when primitive fill && Ast_compare.Id.compare parameter arg = 0 -> Some count
            | _ -> None)
       | _ -> None)
  | _ -> None

(* An all-ones vector widened into a word is a low-bit mask in that word,
   including when the original width is zero. *)
let extended_ones exp =
  match zero_extension exp with
  | Some (word, width) when not (effectful width || returns_early width) ->
      word_fill_argument ["sail_ones"] word
  | _ -> None

let empty_width n =
  Option.fold ~none:false ~some:(Big_int.equal Big_int.zero) (Types.branch_constant n)

(* A literal slice covering its input word cannot fail a bounds check. *)
let full_word_slice word high low =
  let literal exp = match strip_returns exp with
    | E_aux (E_lit (L_aux (L_num n, _)), _) -> Some n
    | _ -> None in
  match word_width (env_of word) (typ_of word), literal high, literal low with
  | Some width, Some high, Some low ->
      Big_int.equal low Big_int.zero && Big_int.greater_equal high low
      && Option.fold ~none:false ~some:(Big_int.equal (Big_int.succ high))
           (get_nexp_constant (Types.simplified (Types.expand width)))
  | _ -> false

(* The empty operand contributes no digits. Erase only literals or fills
   with size expressions that can be discarded without evaluating a call
   of the model or an external. *)
let empty_concatenation_operand ~is_empty part =
  let rec simple_size exp =
    match strip_returns exp with
    | E_aux ((E_lit _ | E_id _ | E_sizeof _), _) -> true
    | E_aux (E_app (id, [word; high; low]), _)
      when not (direct_call id) && string_of_id id = "subrange_bits" ->
        full_word_slice word high low && simple_size word
    | E_aux (E_app (id, arguments), _) when not (direct_call id)
        && List.mem (string_of_id id) ["__id"; "bitvector_length"; "sub_atom"; "mult_atom"] ->
        List.for_all simple_size arguments
    | _ -> false in
  Option.fold ~none:false ~some:is_empty (word_width (env_of part) (typ_of part))
  && not (effectful part || returns_early part)
  && (match strip_returns part with
      | E_aux (E_lit (L_aux ((L_bin _ | L_hex _), _)), _) -> true
      | _ ->
          match word_fill_argument ["Ones"; "Zeros"; "sail_ones"; "sail_zeros"] part with
          | Some count -> simple_size count
          | None -> false)

exception Empty_dimension

(* Graded's subrange already extends its selected digits with zeros to
   the result width. For a dynamic intermediate slice, emit it directly
   at the width fixed by Sail's zero extension. *)
let widened_subrange exp =
  match zero_extension exp with
  | Some (slice, width) when not (effectful width || returns_early width) ->
      (match strip_returns slice with
       | E_aux (E_app (operation, [word; high; low]), _)
         when not (direct_call operation) && string_of_id operation = "subrange_bits" ->
           let fixed = Option.bind (word_width (env_of slice) (typ_of slice))
               (fun size -> get_nexp_constant (Types.simplified (Types.expand size))) in
           if Option.is_some fixed then None else Some (word, high, low)
       | _ -> None)
  | _ -> None

let lowered_word_operands (E_aux (aux, _) as exp) =
  match aux with
  | E_internal_plet (bound,
      (E_aux (E_assert (E_aux (E_lit (L_aux (L_false, _)), _), _), _) as assertion), _)
    when is_unit_pattern bound ->
      (* A failed assertion ends the computation before the binder or
         continuation can use any of its typed words. *)
      Some [assertion]
  | E_app (id, [left; right]) when string_of_id id = "bitvector_concat" && not (direct_call id) ->
      (* Signature analysis must not depend on the current declaration's
         width substitutions, which have not been installed yet. *)
      let is_empty width =
        let width = get_nexp_constant (Types.simplified (Types.expand width)) in
        Option.fold ~none:false ~some:(Big_int.equal Big_int.zero) width in
      let parts = List.filter (fun part -> not (empty_concatenation_operand ~is_empty part)) [left; right] in
      if List.length parts = 2 then None else Some parts
  | _ ->
      match formatted_extension exp with
      | Some (word, width) -> Some [word; width]
      | None ->
          (match widened_subrange exp with
           | Some (word, high, low) -> Some [word; high; low]
           | None -> Option.map (fun count -> [count]) (extended_ones exp))

(* A tuple of temporaries whose components the body names at once, as in
   [let (tup__0, tup__1) = f x in let result = tup__0 in …]: the names the
   components are given. A component returned directly is the result.
   Other unnamed components are named by position. *)
let tuple_names ctx bound body =
  let rec components (P_aux (aux, _)) =
    match aux with P_tuple parts -> parts | P_typ (_, inner) -> components inner | _ -> [] in
  let parts = List.map (fun part -> Option.map string_of_id (bound_id part)) (components bound) in
  let temporaries =
    List.filter is_temporary (List.filter_map Fun.id parts) in
  let rec target (E_aux (aux, _)) =
    match aux with E_id id -> Some (string_of_id id) | E_typ (_, inner) -> target inner | _ -> None in
  (* A word component split into variables by slices, as
     [(c, bt2 @ bt) = f x] splits its word, is named after them in
     order: [bt2_bt]. *)
  let rec sliced (E_aux (aux, _)) =
    match aux with
    | E_app (f, [word; _; _]) when string_of_id f = "subrange_bits" -> target word
    | E_typ (_, inner) -> sliced inner
    | _ -> None in
  (* A component stored in a field of a record, as
     [(except.syndrome, except.syndrome2) = f x] assigns its components:
     [{ except with syndrome = tup__0 }]. The component is named after
     the field. *)
  let rec stored (E_aux (aux, _)) =
    match aux with
    | E_struct_update (_, [FE_aux (FE_fexp (field, value), _)]) ->
        Option.map (fun tmp -> (tmp, string_of_id field)) (target value)
    | E_typ (_, inner) -> stored inner
    | _ -> None in
  (* A component stored in a slice of a variable, as
     [(iss2, iss[24 .. 14]) = f x] assigns its components:
     [update_subrange_bits(iss, 24, 14, tup__1)]. The component is named
     after the variable and the positions of the slice: [iss_24_14], or
     [iss_slice] when they are not numbers. *)
  let rec in_slice (E_aux (aux, _)) =
    let number (E_aux (aux, _)) =
      match aux with E_lit (L_aux (L_num n, _)) -> Some (Big_int.to_string n) | _ -> None in
    match aux with
    | E_app (f, [base; high; low; value]) when string_of_id f = "update_subrange_bits" ->
        (match (target base, number high, number low, target value) with
         | Some variable, Some high, Some low, Some tmp -> Some (tmp, variable ^ "_" ^ high ^ "_" ^ low)
         | Some variable, _, _, Some tmp -> Some (tmp, variable ^ "_slice")
         | _ -> None)
    | E_typ (_, inner) -> in_slice inner
    | _ -> None in
  let rec names found slices (E_aux (aux, _) as whole) =
    match aux with
    | E_let (named, rhs, rest) | E_internal_plet (named, rhs, rest) ->
        (match (target rhs, sliced rhs, bound_id named) with
         | Some tmp, _, Some id when List.mem tmp temporaries -> names ((tmp, Naming.local (string_of_id id)) :: found) slices rest
         | None, Some tmp, Some id when List.mem tmp temporaries -> names found ((tmp, string_of_id id) :: slices) rest
         | None, None, _ ->
             (match (stored rhs, in_slice rhs) with
              | Some (tmp, field), _ when List.mem tmp temporaries && not (List.mem_assoc tmp found) ->
                  names ((tmp, Naming.local field) :: found) slices rest
              | None, Some (tmp, slice) when List.mem tmp temporaries && not (List.mem_assoc tmp found) ->
                  names ((tmp, Naming.local slice) :: found) slices rest
              | _ -> (found, slices))
         | _ -> (found, slices))
    | _ ->
        (match (match stored whole with Some _ as result -> result | None -> in_slice whole) with
         | Some (tmp, name) when List.mem tmp temporaries && not (List.mem_assoc tmp found) ->
             ((tmp, Naming.local name) :: found, slices)
         | _ -> (found, slices)) in
  if temporaries = [] then []
  else
    let found, slices = names [] [] body in
    let split =
      List.filter_map (fun tmp ->
        match List.rev (List.filter_map (fun (t, v) -> if t = tmp then Some v else None) slices) with
        | [] -> None
        | parts when not (List.mem_assoc tmp found) -> Some (tmp, Naming.local (String.concat "_" parts))
        | _ -> None) temporaries in
    let inferred = found @ split in
    let renames = inferred @ ctx.renames in
    let siblings = List.filter_map (Option.map (fun sail ->
      match List.assoc_opt sail renames with Some name -> name | None -> variable_name sail)) parts in
    let returned = match strip_returns body with E_aux (E_id id, _) -> Some (string_of_id id) | _ -> None in
    let _, _, names = List.fold_left (fun (position, taken, names) part ->
      match part with
      | Some tmp when is_temporary tmp && not (named_temporary tmp) && not (List.mem_assoc tmp renames) ->
          let base = if returned = Some tmp then "result" else "component_" ^ string_of_int position in
          let name = fresh_pattern_name ctx body ~taken base in
          position + 1, name :: taken, (tmp, name) :: names
      | _ -> position + 1, taken, names) (1, siblings, inferred) parts in
    names

(* Generated match binders also occur in constructor payloads, for example
   when Sail moves literal tests out of a mapping pattern. Reserve names
   across the whole pattern before assigning names to those binders. *)
let match_component_names ctx pat body =
  let unnamed source =
    is_temporary source && not (named_temporary source) && not (List.mem_assoc source ctx.renames) in
  let rec candidates (P_aux (aux, _) as pat) =
    match aux with
    | P_tuple parts -> tuple_names ctx pat body @ List.concat_map candidates parts
    | P_app (_, parts) ->
        List.concat_map (fun part ->
          match bound_id part with
          | Some id when unnamed (string_of_id id) -> [string_of_id id, "operand"]
          | Some _ -> []
          | None -> candidates part) parts
    | P_typ (_, inner) | P_var (inner, _) -> candidates inner
    | _ -> [] in
  match List.filter (fun (source, _) -> unnamed source) (candidates pat) with
  | [] -> []
  | candidates ->
      let taken = List.map snd ctx.renames @ List.filter_map (fun id ->
        let name = string_of_id id in
        if not (is_temporary name) || named_temporary name then Some (variable_name name) else None)
        (Spec_analysis.bindings_from_pat pat) in
      let assign (taken, renames) (source, base) =
        if List.mem_assoc source renames then taken, renames
        else
          let name = fresh_pattern_name ctx body ~taken base in
          name :: taken, (source, name) :: renames in
      snd (List.fold_left assign (taken, []) candidates)

(* A component of a tuple of temporaries that a binding's value returns,
   as in [let fptype = (let (tup_0, _, _) = f x in tup_0) in …], which
   Sail's rewrites make of an assignment of the component to a variable:
   the component is named after the variable. *)
let rec returned variable exp =
  let rec components (P_aux (aux, _)) =
    match aux with P_tuple parts -> parts | P_typ (_, inner) -> components inner | _ -> [] in
  match strip_returns exp with
  | E_aux ((E_let (inner, _, body) | E_internal_plet (inner, _, body)), _) ->
      (match strip_returns body with
       | E_aux (E_id temp, _)
         when is_temporary (string_of_id temp)
              && List.exists (fun part -> Option.map string_of_id (bound_id part) = Some (string_of_id temp)) (components inner) ->
           [(string_of_id temp, Naming.local variable)]
       | _ -> returned variable body)
  | E_aux (E_if (_, yes, no), _) -> returned variable yes @ returned variable no
  | _ -> []

let returned_names bound rhs =
  match bound_id bound with Some variable -> returned (string_of_id variable) rhs | None -> []

(* The same for a conditional one of whose branches is a variable, which
   the other assigns: [if c then (let (tup_0, _) = f x in tup_0) else
   high]. *)
let branch_names yes no =
  match (strip_returns yes, strip_returns no) with
  | _, E_aux (E_id variable, _) when not (is_temporary (string_of_id variable)) -> returned (string_of_id variable) yes
  | E_aux (E_id variable, _), _ when not (is_temporary (string_of_id variable)) -> returned (string_of_id variable) no
  | _ -> []

(* A complete table that assigns each constructor its ordinal is the index
   operation generated with the datatype. The order of the match arms can
   differ from the order of the declaration. *)
let enumeration_index subject scrutinee arms =
  match Type_check.Env.expand_synonyms (env_of subject) (typ_of subject) with
  | Typ_aux (Typ_id id, _) ->
      Option.bind (Types.enumeration_index id) (fun (index, constructors) ->
        let rec agree position = function
          | [] -> true
          | constructor :: rest ->
              List.assoc_opt (G.Constructor_pattern (constructor, [])) arms
                = Some (G.Literal (string_of_int position))
              && agree (position + 1) rest in
        if List.length arms = List.length constructors && agree 0 constructors then
          Some (G.Apply (G.Name index, [scrutinee]))
        else None)
  | _ -> None

(* The value of an integer whose type names a width variable, such as a
   parameter that only gives a width or a variable that the signature's
   change of variables solves for. *)
let rec sized ctx exp =
  match Type_check.destruct_atom_nexp (env_of exp) (typ_of exp) with
  | Some (Nexp_aux (Nexp_var kid, _) as n) ->
      (match List.assoc_opt (string_of_kid kid) ctx.sizes with
       | Some size -> Some (size ())
       | None when not (nexp_identical (Types.changed n) n) -> Some (size_number ctx (env_of exp) n)
       | None -> None)
  | _ -> None

and numeric ctx exp : G.term * kind =
  let (E_aux (aux, _)) = exp in
  (* Most constructors already determine the kind of their result. Ask Sail
     about the expression's type only when choosing a representation. *)
  let own = lazy (kind_of_typ (env_of exp) (typ_of exp)) in
  let binary op left right =
    let left = numeric ctx left and right = numeric ctx right in
    (* Sums and products of naturals are natural whatever Sail's type
       says; a difference is natural only where Sail proves it. *)
    let kind =
      if snd left = Natural && snd right = Natural && (op <> G.minus || Lazy.force own = Natural)
      then Natural else Integer in
    (infix (arithmetic_role kind op) op (coerce kind left) (coerce kind right), kind) in
  let numeric_case subject scrutinee arms =
    let kind = if List.for_all (fun (_, (_, kind)) -> kind = Natural) arms then Natural else Integer in
    let arms = List.map (fun (pattern, number) -> (pattern, coerce kind number)) arms in
    let index = if kind = Natural then enumeration_index subject scrutinee arms else None in
    match index with
    | Some index -> (index, kind)
    | None -> (dense_numeric_case ctx subject scrutinee arms, kind) in
  match aux with
  | E_lit lit -> (match literal lit with term, Some kind -> (term, kind) | term, None -> (term, Lazy.force own))
  | E_id id ->
      (match local_entry ctx (string_of_id id) with
       | Some { term; kind = Some kind; _ } -> (term, kind)
       | Some { term; kind = None; _ } -> (term, Lazy.force own)
       | None ->
           (match sized ctx exp with
            | Some number -> number
            | None -> (G.Name (constant_name (string_of_id id)), Lazy.force own)))
  | E_field (record, field) ->
      let owner = record_name (env_of record) (typ_of record) in
      let field = string_of_id field in
      let kind =
        if Types.is_memory_request_v2 owner && List.mem field ["size"; "num_tag"] then Natural
        else match Types.record_field_type ~record:owner field with
          | Some typ when Type_check.destruct_numeric typ <> None || is_integer (env_of exp) typ ->
              stored_number_kind typ
          | _ -> Lazy.force own in
      (value ctx exp, kind)
  | E_typ (_, inner) -> numeric ctx inner
  | E_if _ when Option.is_some (literal_chain exp) ->
      (* The arms of a case by literals have one kind, as a conditional's
         branches do. *)
      let ((subject, _, _, _) as chain) = Option.get (literal_chain exp) in
      let scrutinee, arms, last, ctx = literal_case ctx chain in
      let arms = List.map (fun (pattern, branches, yes) -> (pattern, numeric branches yes)) arms
                 @ [ (G.Wildcard, numeric ctx last) ] in
      numeric_case subject scrutinee arms
  | E_if (condition, yes, no) ->
      (* The branches of a conditional number have one kind. *)
      let yes = numeric ctx yes and no = numeric ctx no in
      let kind = if snd yes = Natural && snd no = Natural then Natural else Integer in
      (G.If (value ctx condition, coerce kind yes, coerce kind no), kind)
  | E_match (scrutinee, arms) ->
      let arms = List.map (arm ~scrutinee ctx numeric) (trim_exhaustive_constructor_default scrutinee arms) in
      numeric_case scrutinee (match_value ctx scrutinee) arms
  | E_sizeof nexp -> size_number ctx (env_of exp) nexp
  | E_app (f, arguments) when direct_call f ->
      let term = model_call ctx exp f arguments in
      let kind = match Hashtbl.find_opt callees (string_of_id f) with
        | Some callee -> callee.result_kind
        | None -> Lazy.force own in
      if kind = Integer && Lazy.force own = Natural then (coerce Natural (term, kind), Natural) else (term, kind)
  | E_app (f, arguments) ->
      (match (string_of_id f, arguments) with
       | ("add_atom" | "add_int"), [l; r] -> binary G.plus l r
       | ("sub_atom" | "sub_int"), [l; r] -> binary G.minus l r
       | ("mult_atom" | "mult_int"), [l; r] -> binary G.times l r
       | ("negate_atom" | "neg_int"), [x] -> (use "integer negate"; (G.Prefix (Library.name "integer negate", 10, coerce Integer (numeric ctx x)), Integer))
       (* The value of a word at any width, which the word's own type
          must fix when nothing else does. *)
       | ("UInt" | "UInt0" | "unsigned"), [x] | "UInt1", [_; x] ->
           (unsigned_word ctx x, Natural)
       | ("SInt" | "SInt0" | "signed"), [x] | "SInt1", [_; x] when is_dynamic x ->
           (library "runtime bitvector signed" [value ctx x], Integer)
       (* A word of a width bounded at run time is read in two's complement
          at its own width. *)
       | ("SInt" | "SInt0" | "signed"), [x] | "SInt1", [_; x] when is_bounded x ->
           (library "signed" [library "sign_extend_from" [word_size ctx x; value ctx x]], Integer)
       | ("SInt" | "SInt0" | "signed"), [x] | "SInt1", [_; x] -> (library "signed" [ascribe x (value ctx x)], Integer)
       | "bitvector_length", [x] -> (word_size ctx x, Natural)
       | "vector_length", [entries] ->
           (library "list length" [value ctx entries], Natural)
       | "string_length", [text] when implements_external "string_length" ->
           (library "list length" [value ctx text], Natural)
       | name, _ when List.mem name library_primitives && not (implements_external name) ->
           unsupported "the Sail library's %s, which the binding table does not review" name
       | name, _ when List.exists contains_dynamic_word arguments ->
           unsupported "%s on a bitvector of runtime width" name
       (* The carrier has extra clear digits above the effective width. *)
       | "count_leading_zeros", [x] when is_bounded x ->
           let length = library "bit_length" [library "unsigned" [ascribe x (value ctx x)]] in
           (infix "natural minus" G.minus (word_size ctx x) length, Natural)
       | "count_leading_zeros", [x] ->
           (library "leading_zeros" [ascribe x (value ctx x)], Natural)
       | "count_trailing_zeros", [x] when is_bounded x ->
           let unsigned = library "unsigned" [ascribe x (value ctx x)] in
           (library "zeros_below" [unsigned; word_size ctx x], Natural)
       | "count_trailing_zeros", [x] ->
           (library "trailing_zeros" [ascribe x (value ctx x)], Natural)
       (* An integer with the digits of a window replaced by a word, in two's
          complement: the integer less its window, which is the floored
          quotient by a power of two and the remainder by the window's,
          plus the word, each scaled by the power of two of the first digit. *)
       | "set_slice_int", [width; i; low; x] ->
           let n = numeric ctx i and power = (two_to ctx low, Natural) in
           let window = floored_remainder (floored_divide n power) (two_to ctx width, Natural) in
           let integer (term, kind) = coerce Integer (term, kind) in
           let word_part = multiply (library "unsigned" [ascribe x (value ctx x)], Natural) power in
           let removed = infix "integer minus" G.minus (integer n) (integer (multiply window power)) in
           (infix "integer plus" G.plus removed (integer word_part), Integer)
       (* Shifts of integers by a natural amount are products and floored
          quotients by powers of two: [8 << n] is [8 ⋅ 2 ^ n]. *)
       | "pow2", [n] -> (two_to ctx n, Natural)
       | ("_shl_int_general" | "_shr_int_general"), [m; n] when not (nonnegative ctx n) ->
           (* A shift by an amount that may be negative shifts the other
              way by its magnitude. *)
           let m = numeric ctx m and n_term = coerce Integer (numeric ctx n) in
           let power = (infix "natural power" G.power (G.Literal "2") (library "magnitude" [n_term]), Natural) in
           let left = multiply m power and right = floored_divide m power in
           let left, right = if string_of_id f = "_shl_int_general" then (left, right) else (right, left) in
           let kind = if snd left = Natural && snd right = Natural then Natural else Integer in
           let test = infix "integer less_equal" G.less_equal (G.Literal "0") n_term in
           (G.If (test, coerce kind left, coerce kind right), kind)
       | ("_shl1" | "_shl8" | "_shl32" | "_shl_int" | "_shl_int_general"), [m; n] ->
           (match numeric ctx m with
            | G.Literal "1", _ -> (two_to ctx n, Natural)
            | m -> multiply m (two_to ctx n, Natural))
       | ("_shr32" | "_shr_int" | "_shr_int_general"), [m; n] -> floored_divide (numeric ctx m) (two_to ctx n, Natural)
       | ("quot_round_zero" | "rem_round_zero"), [a; b] ->
           let role = if string_of_id f = "quot_round_zero" then "truncated_quotient" else "truncated_remainder" in
           (library role [coerce Integer (numeric ctx a); coerce Integer (numeric ctx b)], Integer)
       | ("ediv_nat" | "quot_positive_round_zero"), [a; b] -> (infix "natural divide" G.divide (natural ctx a) (natural ctx b), Natural)
       | ("emod_nat" | "rem_positive_round_zero"), [a; b] -> (infix "natural modulo" G.modulo (natural ctx a) (natural ctx b), Natural)
       (* The Euclidean quotient and remainder of naturals, as of the
          sizes in DecodeBitMasks's [assert(constraint('esize * div('M,
          'esize) == 'M))], are those of the naturals. *)
       | ("ediv_int" | "emod_int"), [a; b] when kind_of_typ (env_of a) (typ_of a) = Natural && kind_of_typ (env_of b) (typ_of b) = Natural ->
           let op, role = if string_of_id f = "ediv_int" then (G.divide, "natural divide") else (G.modulo, "natural modulo") in
           (infix role op (natural ctx a) (natural ctx b), Natural)
       (* By a divisor that Sail proves positive, the Euclidean quotient
          and remainder are the floored ones, and the remainder is a
          natural number below the divisor. *)
       | "ediv_int", [a; b] when positive b -> floored_divide (numeric ctx a) (numeric ctx b)
       | "emod_int", [a; b] when positive b ->
           (coerce Natural (floored_remainder (numeric ctx a) (numeric ctx b)), Natural)
       | ("ediv_int" | "emod_int"), [_; _] ->
           unsupported "%s by a divisor that Sail does not prove positive" (string_of_id f)
       | ("abs_int_atom" | "abs_int_plain"), [x] -> (library "magnitude" [coerce Integer (numeric ctx x)], Natural)
       (* The lesser or greater of two numbers, by a comparison. *)
       | ("min_int" | "max_int"), [a; b] ->
           let a = numeric ctx a and b = numeric ctx b in
           let kind = if snd a = Natural && snd b = Natural then Natural else Integer in
           let a = coerce kind a and b = coerce kind b in
           let op = if string_of_id f = "min_int" then G.less_equal else G.less in
           let test = infix (arithmetic_role kind op) op a b in
           ((if string_of_id f = "min_int" then G.If (test, a, b) else G.If (test, b, a)), kind)
       | "fdiv_int", [a; b] -> floored_divide (numeric ctx a) (numeric ctx b)
       (* The floored remainder by a divisor that Sail proves positive is
          a natural number below it. *)
       | "fmod_int", [a; b] when positive b ->
           (coerce Natural (floored_remainder (numeric ctx a) (numeric ctx b)), Natural)
       | "fmod_int", [a; b] -> floored_remainder (numeric ctx a) (numeric ctx b)
       | "__id", [x] -> numeric ctx x
       (* [value] sends every arithmetic primitive back here, so one that
          no arm above translates must be refused, not passed back. *)
       | name, _ when is_arithmetic name -> unsupported "the arithmetic primitive %s with %d arguments" name (List.length arguments)
       | _ -> (value ctx exp, Lazy.force own))
  | _ -> (value ctx exp, Lazy.force own)

(* Whether a number is a natural, as its kind or Sail's constraints show. *)
and nonnegative ctx exp =
  snd (numeric ctx exp) = Natural || kind_of_typ (env_of exp) (typ_of exp) = Natural || known_nonnegative ctx exp

(* Whether Sail proves an integer positive from its type. *)
and positive exp =
  match Type_check.destruct_atom_nexp (env_of exp) (typ_of exp) with
  | Some n -> (try Numeric_proof.prove __POS__ (env_of exp) (nc_gt n (nint 0)) with Type_error.Type_error _ -> false)
  | None -> false

(* Two to a natural power. *)
and two_to ctx n =
  match natural ctx n with
  | G.Literal k as n ->
      (match Constant_arithmetic.power_of_two k with
       | Some value -> G.Literal value
       | None -> infix "natural power" G.power (G.Literal "2") n)
  | n -> infix "natural power" G.power (G.Literal "2") n

and multiply (l, lk) (r, rk) =
  if lk = Natural && rk = Natural then (infix "natural times" G.times l r, Natural)
  else (infix "integer times" G.times (coerce Integer (l, lk)) (coerce Integer (r, rk)), Integer)

(* Sail's floored division and its remainder: of naturals, the library's
   [div] and [mod], and of integers, its floored quotient and remainder. *)
and floored_divide (l, lk) (r, rk) =
  if lk = Natural && rk = Natural then (infix "natural divide" G.divide l r, Natural)
  else (library "floored_quotient" [coerce Integer (l, lk); coerce Integer (r, rk)], Integer)

and floored_remainder (l, lk) (r, rk) =
  if lk = Natural && rk = Natural then (infix "natural modulo" G.modulo l r, Natural)
  else (library "floored_remainder" [coerce Integer (l, lk); coerce Integer (r, rk)], Integer)

(* A shift of a word. An amount that may be negative is read as a
   position, by its natural part, so that it shifts by nothing when it is
   negative, as in Sail's libraries for theorem provers. *)
and word_shift ctx role op x n = infix role op (value ctx x) (position ctx n)

and shift_by_word ctx role op x amount =
  let count = library "unsigned" [ascribe amount (value ctx amount)] in
  infix role op (value ctx x) count

(* Convert the integer modulo the word's carrier before the operation. *)
and word_integer_arithmetic ctx role op x i =
  let amount =
    match numeric ctx i with
    | (G.Literal _ as literal), _ -> literal
    | n, Natural -> library "from_natural" [n]
    | n, Integer -> library "of_int" [n] in
  infix role op (value ctx x) amount

(* The width of a word, from its type when the width is known there. A
   width bounded at run time is never the width of the word holding it. *)
and word_size ctx exp =
  let env = env_of exp in
  match word_width env (typ_of exp) with
  | Some width when Types.is_dynamic width -> library "runtime bitvector size" [value ctx exp]
  | Some width when Types.is_bounded width -> size ctx env width
  | Some width -> (try size ctx env width with Unsupported _ -> library "width" [value ctx exp])
  | None -> library "width" [value ctx exp]

and unsigned_word ctx exp =
  if is_dynamic exp then library "runtime bitvector value" [value ctx exp]
  else library "unsigned" [ascribe exp (value ctx exp)]

and dynamic_digits ctx exp =
  let env = env_of exp in
  match word_width env (typ_of exp) with
  | Some width -> size ctx env width
  | None -> unsupported "a runtime bitvector without a width"

(* The value of a width, as a natural number. *)
and size ctx env nexp = coerce Natural (size_number ctx env nexp)

and size_number ctx env nexp =
  (* Size variables may be signed even when the complete word width is
     nonnegative. Evaluate the expression over integers before converting
     its final value, rather than taking the magnitude of each variable or
     truncating an intermediate subtraction. *)
  let rec number nexp =
    match get_nexp_constant nexp with
    | Some n ->
        if Big_int.less n Big_int.zero then (G.Literal (Big_int.to_string n), Integer)
        else (natural_literal n, Natural)
    | None ->
        match nexp with
        | Nexp_aux (Nexp_var kid, _) ->
            let name = string_of_kid kid in
            (match List.assoc_opt name ctx.sizes with
             | Some value -> value ()
             | None -> bound_size ctx env kid)
        | Nexp_aux ((Nexp_sum (a, b) | Nexp_minus (a, b) | Nexp_times (a, b)) as aux, _) ->
            let a = number a and b = number b in
            let op = match aux with Nexp_sum _ -> G.plus | Nexp_minus _ -> G.minus | _ -> G.times in
            let kind = if op <> G.minus && snd a = Natural && snd b = Natural then Natural else Integer in
            (infix (arithmetic_role kind op) op (coerce kind a) (coerce kind b), kind)
        | Nexp_aux (Nexp_app (id, [a; b]), _) when string_of_id id = "div" -> floored_divide (number a) (number b)
        | Nexp_aux (Nexp_exp exponent, _) ->
            let value = number exponent in
            if snd value = Integer &&
               not (try Numeric_proof.prove __POS__ env (nc_gteq exponent (nint 0))
                    with Type_error.Type_error _ -> false) then
              unsupported "a possibly negative width exponent %s" (string_of_nexp exponent);
            (infix "natural power" G.power (G.Literal "2") (coerce Natural value), Natural)
        | Nexp_aux (Nexp_if (test, yes, no), _) ->
            let yes = number yes and no = number no in
            let kind = if snd yes = Natural && snd no = Natural then Natural else Integer in
            (G.If (condition test, coerce kind yes, coerce kind no), kind)
        | _ -> unsupported "the width %s" (string_of_nexp nexp)
  and condition (NC_aux (aux, _) as test) =
    let compare op a b = numeric_comparison op (number a) (number b) in
    (* A checked Boolean can name an entire width test, including fresh
       indices that are not available as separate runtime values. *)
    let witness (name, local) =
      match Type_check.Env.lookup_id (mk_id name) env with
      | Local (Immutable, typ) ->
          (match Type_check.destruct_atom_bool env typ with
           | Some refinement when Ast_compare.NC.compare refinement test = 0 -> Some local.term
           | _ -> None)
      | _ -> None in
    let direct () = match aux with
    | NC_true -> G.Name "True"
    | NC_false -> G.Name "False"
    | NC_var _ when Numeric_proof.prove __POS__ env test -> G.Name "True"
    | NC_var _ when Numeric_proof.prove __POS__ env (nc_not test) -> G.Name "False"
    | NC_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) -> compare G.equal a b
    | NC_not_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) -> compare G.unequal a b
    | NC_le (a, b) -> compare G.less_equal a b
    | NC_ge (a, b) -> compare G.less_equal b a
    | NC_lt (a, b) -> compare G.less a b
    | NC_gt (a, b) -> compare G.less b a
    | NC_and (a, b) -> both (condition a) (condition b)
    | NC_or (a, b) -> either (condition a) (condition b)
    | NC_app (id, [A_aux (A_bool inner, _)]) when string_of_id id = "not" -> negated (condition inner)
    | NC_set (n, values) ->
        (match List.map (fun value -> compare G.equal n (nconstant value)) values with
         | first :: rest -> List.fold_left either first rest
         | [] -> G.Name "False")
    | _ -> unsupported "the width condition %s" (string_of_n_constraint test) in
    try direct () with Unsupported _ as error ->
      match List.find_map witness ctx.locals with Some term -> term | None -> raise error in
  number (Types.changed nexp)

(* Sail names the existential index opened by binding an integer [x] as
   ['_#x]. The checked type in the current scope must name this index.
   A constant must also name it in the whole model's environment. *)
and bound_size ctx env kid =
  let name = string_of_kid kid in
  let prefix = "'_#" in
  let offset = String.length prefix in
  let refuse () = unsupported "the width %s" name in
  if not (String.starts_with ~prefix name) then refuse ();
  let sail = String.sub name offset (String.length name - offset) in
  match Type_check.Env.lookup_id (mk_id sail) env with
  | Local (Immutable, typ)
    when Option.fold ~none:false ~some:(nexp_identical (nvar kid)) (Type_check.destruct_atom_nexp env typ) ->
      (match local_entry ctx sail with
       | Some { term; kind = Some kind; _ } -> (term, kind)
       | Some _ -> refuse ()
       | None ->
           (match Hashtbl.find_opt constant_widths sail with
            | Some (index, kind) when nexp_identical index (nvar kid) ->
                (G.Name (constant_name sail), kind)
            | _ -> refuse ()))
  | _ -> refuse ()

(* A dense numeric match is a lookup with an explicit default. A flat
   table avoids expanding every key into a pattern test. *)
and dense_numeric_case ctx subject scrutinee arms =
  let fallback () = G.Case (scrutinee, arms) in
  match List.rev arms with
  | (G.Wildcard, default) :: rows when List.length rows >= 16 ->
      let entries = List.filter_map (function
        | G.Literal_pattern text, value ->
            (match int_of_string_opt text with
             | Some index when index >= 0 && index < 128 -> Some (index, value)
             | _ -> None)
        | _ -> None) rows in
      let size = List.fold_left (fun size (index, _) -> max size (index + 1)) 0 entries in
      if List.length entries <> List.length rows || size > 2 * List.length rows
         || List.length (List.sort_uniq Int.compare (List.map fst entries)) <> List.length rows then
        fallback ()
      else
        let lookup index =
          use "list";
          let values = List.init size (fun index -> Option.value ~default (List.assoc_opt index entries)) in
          library "padded_nth" [default; G.List values; index] in
        let env = env_of subject and typ = typ_of subject in
        (match word_width env typ with
         | Some _ -> lookup (unsigned_word ctx subject)
         | None when is_integer env typ ->
             (match numeric ctx subject with
              | term, Natural -> lookup term
              | term, Integer ->
                  let negative = infix (arithmetic_role Integer G.less) G.less term (G.Literal "0") in
                  G.If (negative, default, lookup (library "natural_part" [term])))
         | None -> fallback ())
  | _ -> fallback ()

(* A bit position or bound, which Sail proves non-negative. *)
and natural ctx exp =
  match numeric ctx exp with
  | term, Natural -> term
  | term, Integer ->
      if kind_of_typ (env_of exp) (typ_of exp) = Natural || known_nonnegative ctx exp then coerce Natural (term, Integer)
      else unsupported "a possibly negative bit position %s" (string_of_exp exp)

(* An unconstrained bit position uses the natural part of the integer,
   matching Lem's machine-word [nat_of_int], which maps negatives to zero.
   The Lem bit-list backend instead reverses negative word shifts; see the
   README for this source-semantics boundary. *)
and position ctx exp =
  if nonnegative ctx exp then natural ctx exp
  else library "natural_part" [coerce Integer (numeric ctx exp)]

(* Whether an integer is a variable bound to a number that the
   translation knows to be natural. *)
and known_nonnegative ctx (E_aux (aux, _)) =
  match aux with
  | E_id id -> (match local_entry ctx (string_of_id id) with Some { nonnegative; _ } -> nonnegative | None -> false)
  | E_typ (_, inner) -> known_nonnegative ctx inner
  | _ -> false

and comparison ctx op left right =
  numeric_comparison op (numeric ctx left) (numeric ctx right)

(* Whether the bounds [high] and [low] of a slice are those of the whole
   result word counted from bit 0, so that the slice is a resize. *)
and whole_slice env typ high low =
  let zero = match low with E_aux (E_lit (L_aux (L_num n, _)), _) -> Big_int.equal n Big_int.zero | _ -> false in
  let rec constant (E_aux (aux, _)) = match aux with E_lit _ -> true | E_typ (_, inner) -> constant inner | _ -> false in
  zero
  && (not (constant high))
  &&
  match (word_width env typ, Type_check.destruct_atom_nexp env (typ_of high)) with
  | Some width, Some top -> Numeric_proof.prove __POS__ env (nc_eq width (nsum top (nint 1)))
  | _ -> false

(* A chain of tests against literals as a case: its scrutinee, each arm's
   pattern with the context its conditional's branch is translated in and
   its body, the default, and the default's context. A literal is written
   as its value is, a word in the digits Sail gives it; the case matches by
   the equality test of the scrutinee's type, so the theory imports it. *)
and literal_case ctx (subject, kind, tests, last) =
  (* Graded compiles literal alternatives to Boolean equality guards. *)
  use "boolean";
  let scrutinee = match kind with
    | String_literal -> use "string equal"; value ctx subject
    | Word_literal -> use "word equal"; use "word numeral"; ascribe subject (value ctx subject)
    | Integer_literal ->
        let term, number = numeric ctx subject in
        if number = Integer then use "integer";
        use (arithmetic_role number G.equal);
        term in
  let natural = match kind with
    | Integer_literal -> snd (numeric ctx subject) = Natural
    | String_literal | Word_literal -> false in
  let pattern (L_aux (aux, _) as lit) =
    match aux with
    | L_string _ -> (match literal lit with
        | G.Literal text, _ -> text
        | _ -> unsupported "a string literal pattern")
    | L_num n when Big_int.greater_equal n Big_int.zero -> use "natural numeral"; Big_int.to_string n
    | L_num n when natural ->
        unsupported "a test of a natural number against the negative literal %s" (Big_int.to_string n)
    | L_num n -> use "natural numeral"; "-" ^ Big_int.to_string (Big_int.negate n)
    | L_bin digits -> "0b" ^ string_of_bin_lit ~group_separator:"" digits
    | L_hex digits -> "0x" ^ string_of_hex_lit ~group_separator:"" ~case:Uppercase digits
    | _ -> unsupported "a literal pattern of this kind" in
  let arms, ctx = List.fold_left (fun (arms, ctx) (lit, conditional, yes) ->
      let no = match conditional with E_aux (E_if (_, _, no), _) -> no | _ -> last in
      let branches = { ctx with renames = branch_names yes no @ ctx.renames } in
      ((G.Literal_pattern (pattern lit), branches, yes) :: arms, branches)) ([], ctx) tests in
  (scrutinee, List.rev arms, last, ctx)

and value ctx exp : G.term =
  let (E_aux (aux, _)) = exp in
  let env = env_of exp in
  match aux with
  | E_lit lit -> fst (literal lit)
  | E_id id ->
      let sail = string_of_id id in
      (match local_entry ctx sail with
       | Some local -> local.term
       | None ->
           if Option.is_some (sized ctx exp) then fst (Option.get (sized ctx exp))
           else if Type_check.is_enum_member id env then
             (ignore (Types.typ (typ_of exp)); G.Name (constructor_name sail))
           else if is_register env id then unsupported "a register read in a pure position"
           else G.Name (constant_name sail))
  | E_ref register -> G.Name (register_lens register)
  | E_typ (_, inner) | E_internal_return inner -> value ctx inner
  | E_tuple parts -> G.Tuple (List.map (value ctx) parts)
  (* A number has the kind of its type where it is a value, though the
     translation may know a natural one where Sail's type does not. *)
  | E_if (condition, yes, no) when decided condition <> None ->
      value_at ctx (typ_of exp) (if decided condition = Some true then yes else no)
  | E_if _ when is_integer env (typ_of exp) -> coerce (kind_of_typ env (typ_of exp)) (numeric ctx exp)
  | E_if _ when Option.is_some (literal_chain exp) ->
      let scrutinee, arms, last, ctx = literal_case ctx (Option.get (literal_chain exp)) in
      let at_result ctx = value_at ctx (typ_of exp) in
      G.Case (scrutinee, List.map (fun (pattern, branches, yes) -> (pattern, at_result branches yes)) arms
                         @ [ (G.Wildcard, at_result ctx last) ])
  | E_if (condition, yes, no) ->
      (* Sail can equate two widths locally under the test, even when
         their Graded word carriers are syntactically different. *)
      let branches = { ctx with renames = branch_names yes no @ ctx.renames } in
      let at_result = value_at branches (typ_of exp) in
      G.If (value ctx condition, at_result yes, at_result no)
  | E_internal_plet (bound, rhs, body)
    when register_read rhs <> None
         && Option.fold ~none:false ~some:(fun id -> List.mem_assoc (string_of_id id) ctx.locals) (bound_id bound) ->
      (* A register read made before the test that contains it. *)
      value ctx body
  | E_let (bound, rhs, body) | E_internal_plet (bound, rhs, body) -> binding ctx bound rhs body value
  | E_vector [single] when Option.is_some (word_width env (typ_of exp)) -> bit_as_word ctx single
  | E_vector _ when Option.is_some (word_width env (typ_of exp)) ->
      unsupported "a bit-vector literal with several or no individual bits"
  | E_vector elements ->
      use "list";
      G.List (List.map (value ctx) elements)
  | E_list elements ->
      use "list";
      let element_type = match Type_check.Env.expand_synonyms env (typ_of exp) with
        | Typ_aux (Typ_app (id, [A_aux (A_typ element, _)]), _) when string_of_id id = "list" -> element
        | _ -> unsupported "a list literal without a list type" in
      let element expression =
        if is_integer env element_type then coerce (kind_of_typ env element_type) (numeric ctx expression)
        else value ctx expression in
      G.List (List.map element elements)
  | E_field (record, field) ->
      let read = G.Apply (G.Name (field_name record field), [value ctx record]) in
      if boolean_field record field then as_word read else read
  | E_struct_update (record, updates) -> updated ctx record updates (value ctx record)
  | E_struct (_, fields) -> construction ctx exp fields
  | E_app (f, _) when (direct_call f && is_integer env (typ_of exp)) ||
                        (not (direct_call f) && is_arithmetic (string_of_id f)) ->
      coerce (kind_of_typ env (typ_of exp)) (numeric ctx exp)
  | E_app (f, arguments) -> application ctx exp f arguments
  | E_match _ when is_integer env (typ_of exp) -> coerce (kind_of_typ env (typ_of exp)) (numeric ctx exp)
  | E_match (scrutinee, arms) ->
      let translated = List.map (arm ~scrutinee ctx value) (trim_exhaustive_constructor_default scrutinee arms) in
      let enum = match Type_check.Env.expand_synonyms (env_of scrutinee) (typ_of scrutinee) with
        | Typ_aux (Typ_id id, _) -> Type_check.Env.is_enum id (env_of scrutinee)
        | _ -> false in
      (match enum, translated with
       | true, [(G.Constructor_pattern (constructor, []), G.Name "True"); (G.Wildcard, G.Name "False")] ->
           equal (value ctx scrutinee) (G.Name constructor)
       | true, [(G.Constructor_pattern (constructor, []), G.Name "False"); (G.Wildcard, G.Name "True")] ->
           unequal (value ctx scrutinee) (G.Name constructor)
       | _ -> G.Case (match_value ctx scrutinee, translated))
  | _ -> unsupported "the expression %s" (string_of_exp exp)

(* A subrange's bounds do not determine its Graded result dimension.
   A match can leave that dimension open, including inside a tuple. *)
and match_value ctx exp =
  let rec annotate (E_aux (aux, _) as exp) term =
    match aux, term with
    | _, G.Subrange _ -> ascribe exp term
    | E_typ (_, inner), _ -> annotate inner term
    | E_tuple parts, G.Tuple terms -> G.Tuple (List.map2 annotate parts terms)
    | _ -> term in
  annotate exp (value ctx exp)

and arm : 'a. ?scrutinee:Type_check.tannot exp -> context ->
    (context -> Type_check.tannot exp -> 'a) -> Type_check.tannot pexp -> G.pattern * 'a =
 fun ?scrutinee ctx body_of (Pat_aux (aux, _)) ->
  match aux with
  | Pat_exp (p, body) ->
      let p = without_unused_temporaries p body in
      (* Sail rewrites numeral patterns to comparisons against bound
         temporaries. Keep those comparisons and name their operands. *)
      let renames = numeral_pattern_names ctx p body @ ctx.renames in
      let renames = Option.fold ~none:renames ~some:(fun scrutinee ->
        matched_value_names { ctx with renames } scrutinee p body @ renames) scrutinee in
      let renames = match_component_names { ctx with renames } p body @ renames in
      let storage = Option.bind scrutinee (expression_storage ctx) in
      let p, inner = pattern ?storage { ctx with renames } p in
      (p, body_of inner body)
  | Pat_when _ -> unsupported "a guarded match arm"

(* A pattern whose temporaries that its arm does not use are wildcards, as
   [b__3 => true] of Sail's match on a word whose bits the arm does not
   name: such a variable binds the whole scrutinee and has no name to
   take. *)
and without_unused_temporaries (P_aux (aux, annot) as pattern) body =
  match aux with
  | P_id id when is_temporary (string_of_id id) && not (occurs (string_of_id id) body) -> P_aux (P_wild, annot)
  | P_tuple parts -> P_aux (P_tuple (List.map (fun part -> without_unused_temporaries part body) parts), annot)
  | P_app (constructor, parts) ->
      P_aux (P_app (constructor, List.map (fun part -> without_unused_temporaries part body) parts), annot)
  | P_struct (record, fields, wildcard) ->
      let fields = List.map (fun (field, part) -> (field, without_unused_temporaries part body)) fields in
      P_aux (P_struct (record, fields, wildcard), annot)
  | P_list parts -> P_aux (P_list (List.map (fun part -> without_unused_temporaries part body) parts), annot)
  | P_cons (head, tail) ->
      P_aux (P_cons (without_unused_temporaries head body, without_unused_temporaries tail body), annot)
  | P_typ (typ, inner) -> P_aux (P_typ (typ, without_unused_temporaries inner body), annot)
  | P_var (inner, variable) -> P_aux (P_var (without_unused_temporaries inner body, variable), annot)
  | _ -> pattern

and record_name env typ =
  match Type_check.Env.expand_synonyms env typ with
  | Typ_aux ((Typ_id id | Typ_app (id, _)), _) -> string_of_id id
  | _ -> ""

and ordinary_record record =
  if List.mem record ["Mem_read_request"; "Mem_write_request"] then
    unsupported "a field access or update of %s, whose representation is not a Sail record" record

and record_field_name owner field =
  ordinary_record owner;
  if Types.is_memory_request_v2 owner then begin
    use "memory request v2";
    Types.memory_request_v2_field (string_of_id field)
  end else Naming.field ~record:owner (string_of_id field)

and field_name record field =
  record_field_name (record_name (env_of record) (typ_of record)) field

and boolean_field record field = Types.boolean_field ~record:(record_name (env_of record) (typ_of record)) (string_of_id field)

(* The value given to a field: a truth value for a field of one digit, and
   a number of the kind of the field's type, which a natural given to an
   integer field is not. *)
and field_value ctx ~record field v =
  if Types.is_memory_request_v2 record && List.mem (string_of_id field) ["size"; "num_tag"]
  then natural ctx v
  else if Types.boolean_field ~record (string_of_id field) then bit_value ctx v
  else
    let env = env_of v in
    match Types.record_field_type ~record (string_of_id field) with
    | Some typ when is_integer env (typ_of v) &&
        (Type_check.destruct_numeric typ <> None || is_integer env typ) ->
        coerce (stored_number_kind typ) (numeric ctx v)
    | Some _ -> value ctx v
    | None ->
        let declared =
          match Type_check.Env.get_record (mk_id record) env with
          | _, fields -> List.find_map (fun (typ, id) -> if Ast_compare.Id.compare id field = 0 then Some typ else None) fields
          | exception Type_error.Type_error _ -> None in
        match declared with
        | Some typ when is_integer env typ && is_integer env (typ_of v) -> coerce (kind_of_typ env typ) (numeric ctx v)
        | _ -> value ctx v

and with_fields ctx ~record updates inner =
  ordinary_record record;
  List.fold_left (fun inner (FE_aux (FE_fexp (field, v), _)) ->
    G.Apply (G.Name ("with_" ^ record_field_name record field), [field_value ctx ~record field v; inner]))
    inner updates

(* A record built from its fields: the structure's constructor applied to
   them in the order the structure declares them. *)
and construction ctx exp fields =
  let env = env_of exp in
  let record = record_name env (typ_of exp) in
  let given = List.map (fun (FE_aux (FE_fexp (field, v), _)) -> (string_of_id field, (field, v))) fields in
  let given_value name =
    match List.assoc_opt name given with
    | Some (_, v) -> v
    | None -> unsupported "a record without its field %s" name in
  match record with
  | "Mem_read_request" | "Mem_write_request" -> memory_request ctx record given_value
  | _ ->
      let _, declared = Type_check.Env.get_record (mk_id record) env in
      let argument (_, field) = field_value ctx ~record field (given_value (string_of_id field)) in
      let role = "sail type " ^ record in
      let structure =
        if Types.is_memory_request_v2 record then (use "memory request v2"; Library.name "memory request v2")
        else if Library.has role then (use role; Library.name role)
        else Naming.type_name record in
      G.Apply (G.Name ("mk_" ^ structure), List.map argument declared)

(* A memory request of Sail's concurrency interface, built from its
   fields: the library's memory access ({!Types.typ}), and for a write
   the value beside it. A write's tag value is not represented, so only
   a write known to have no tag can be represented faithfully. *)
and memory_request ctx record given_value =
  let field name = value ctx (given_value name) in
  let tag =
    if record = "Mem_read_request" then field "tag"
    else match field "tag" with
      | G.Name name when name = constructor_name "None" -> G.Name "False"
      | _ -> unsupported "a write request whose allocation tag may carry a value, which is not represented" in
  use "memory access";
  let access =
    G.Apply (G.Name ("mk_" ^ Library.name "memory access"),
      [field "access_kind"; field "va"; field "pa"; field "translation";
       coerce Natural (numeric ctx (given_value "size")); tag]) in
  if record = "Mem_read_request" then access else G.Tuple [access; field "value"]

(* Test an option's constructor without requiring equality on its payload. *)
and option_test ~present term =
  use "boolean";
  let answer predicate = G.Name (if predicate then "True" else "False") in
  G.Case (term,
    [(G.Constructor_pattern (constructor_name "None", []), answer (not present));
     (G.Constructor_pattern (constructor_name "Some", [G.Wildcard]), answer present)])

(* The sum of two naturals, with literals added. *)
and natural_sum l r =
  match l, r with
  | G.Literal "0", t | t, G.Literal "0" -> t
  | G.Literal a, G.Literal b ->
      (match Constant_arithmetic.add a b with
       | Some value -> G.Literal value
       | None -> infix "natural plus" G.plus l r)
  | _ -> infix "natural plus" G.plus l r

(* The difference of two naturals, truncated at zero, with literals
   subtracted. *)
and natural_difference l r =
  match l, r with
  | t, G.Literal "0" -> t
  | G.Literal a, G.Literal b ->
      (match Constant_arithmetic.subtract a b with
       | Some value -> G.Literal value
       | None -> infix "natural minus" G.minus l r)
  | _ -> infix "natural minus" G.minus l r

(* The digits of a word from [high] down to [low] that Sail's
   [slice_mask(low, high - low + 1)] sets, as the mono-rewrites' tests of
   subranges take them: [mask] of the field's length shifted to [low]. Sail's
   libraries for theorem provers read a negative length and position through
   their natural parts, so a field whose ends are not known to be natural
   has the natural part of its length and of its position. *)
and subrange_mask ctx high low =
  let length, offset =
    if nonnegative ctx high && nonnegative ctx low then
      (natural_difference (natural_sum (natural ctx high) (G.Literal "1")) (natural ctx low), natural ctx low)
    else
      let integer e = coerce Integer (numeric ctx e) in
      (library "natural_part" [infix "integer plus" G.plus (infix "integer minus" G.minus (integer high) (integer low)) (G.Literal "1")],
       position ctx low) in
  let mask = library "mask" [length] in
  match offset with G.Literal "0" -> mask | _ -> infix "shift left" G.shift_left mask offset

(* Test a field for zero digits, complementing the word for a test of
   ones. Clip the mask to a bounded operand's effective width: the bits
   of its carrier outside the Sail word must not affect the test. *)
and subrange_test ctx ~ones x high low =
  let conjunction = infix "word and" G.bit_and in
  let mask = subrange_mask ctx high low in
  let mask = if ones && is_bounded x then conjunction mask (library "mask" [digits ctx x]) else mask in
  let word = value ctx x in
  let checked = if ones then word_not word else word in
  word_equal (conjunction checked mask) (word_zero ())

(* A single digit as a truth value: a field of one digit is read as one,
   the literals are [True] and [False], and Sail's operations on digits are
   those of truth values, exclusive or being inequality; any other digit is
   read with [word_boolean]. *)
and bit_value ctx exp =
  let (E_aux (aux, _)) = exp in
  match aux with
  | E_app (f, _) when direct_call f -> as_boolean (value ctx exp)
  | E_typ (_, inner) -> bit_value ctx inner
  | E_field (record, field) when boolean_field record field -> G.Apply (G.Name (field_name record field), [value ctx record])
  | E_app (getter, [x]) when Option.fold ~none:false ~some:Types.boolean_accessor (Types.field_accessor (string_of_id getter)) ->
      G.Apply (G.Name (Option.get (Types.field_accessor (string_of_id getter))), [value ctx x])
  | E_app (f, [x]) when string_of_id f = "Bit" -> bit_value ctx x
  | E_if (condition, yes, no) -> G.If (value ctx condition, bit_value ctx yes, bit_value ctx no)
  | E_app (f, [x]) when string_of_id f = "not_vec" -> negated (bit_value ctx x)
  | E_app (f, [l; r]) when string_of_id f = "and_vec" -> both (bit_value ctx l) (bit_value ctx r)
  | E_app (f, [l; r]) when string_of_id f = "or_vec" -> either (bit_value ctx l) (bit_value ctx r)
  | E_app (f, [l; r]) when string_of_id f = "xor_vec" -> infix "boolean unequal" G.unequal (bit_value ctx l) (bit_value ctx r)
  | _ ->
      (match value ctx exp with
       | G.Literal "1" -> G.Name "True"
       | G.Literal "0" -> G.Name "False"
       | G.Apply (G.Library "boolean_word", [b]) -> b
       | term -> as_boolean term)

and updated ctx record updates inner =
  with_fields ctx ~record:(record_name (env_of record) (typ_of record)) updates inner

(* A [let], with a pure or monadic body. A renaming [let] is removed; an
   existential width is split into one branch for each of its values. *)
and binding : context -> Type_check.tannot pat -> Type_check.tannot exp -> Type_check.tannot exp ->
    (context -> Type_check.tannot exp -> G.term) -> G.term =
 fun ctx bound rhs body continue ->
  match existential bound rhs with
  | Some (sail, kids, cases, last) ->
      let mentions_width exp =
        occurs sail exp
        || Ast_compare.KidSet.exists (fun kid -> List.exists (fun k -> Ast_compare.Kid.compare k kid = 0) kids) (tyvars_of_typ (typ_of exp)) in
      (* The bindings that do not depend on the width come before the
         split, so that each branch holds only what differs. *)
      let rec split ctx body =
        match body with
        | E_aux ((E_let (bound, rhs, rest) | E_internal_plet (bound, rhs, rest)), _)
          when (not (effectful rhs)) && (not (mentions_width rhs)) && existential bound rhs = None ->
            binding ctx bound rhs rest split
        | _ ->
            let branch n =
              let literal = Big_int.to_string n in
              List.iter (fun kid -> Types.bind_width kid literal) kids;
              let inner = bind_term ctx sail (G.Literal literal) (Some Natural) in
              let inner =
                { inner with sizes = List.map (fun kid -> (string_of_kid kid, fun () -> (G.Literal literal, Natural))) kids @ inner.sizes } in
              continue inner body in
            (* Each branch knows its test, and for a test of a one-digit
               word such as [sf == 1], the other digit's test too. *)
            let knowing condition truth term =
              let test = value ctx condition in
              let term = assume test truth term in
              match (other_digit test, word_width (env_of condition) (typ_of (comparand condition))) with
              | Some other, Some (Nexp_aux (Nexp_constant one, _)) when Big_int.equal one (Big_int.of_int 1) ->
                  assume other (not truth) term
              | _ -> term in
            List.fold_right (fun (condition, n) otherwise ->
              G.If (value ctx condition, knowing condition true (branch n), knowing condition false otherwise)) cases
              (branch last) in
      split ctx body
  | None ->
      (* An alias that a later binder of the variable it names would hide
         is a variable of its own: [let saved = syndrome] before
         [syndrome] is bound again. Only that refusal is retried, so that a
         refusal of the body is not retried at every alias around it. *)
      let rec attempt aliasing =
      (match (if aliasing then alias ctx bound rhs else None) with
       | Some inner ->
           (try continue inner body
            with Unsupported text
              when (match bound_id bound with
                    | Some id -> String.starts_with ~prefix:(Printf.sprintf "the variable %s is hidden by" (string_of_id id)) text
                    | None -> false) ->
              attempt false)
       | None when Option.fold ~none:false ~some:(fun id -> is_loop_bound (string_of_id id)) (bound_id bound)
                   && not (effectful rhs) ->
           let term, kind = numeric ctx rhs in
           continue (bind_term ctx (string_of_id (Option.get (bound_id bound))) term (Some kind)) body
       | None when Option.fold ~none:false ~some:(fun id -> is_temporary (string_of_id id)) (bound_id bound)
                   && not (named_temporary (string_of_id (Option.get (bound_id bound)))
                           && List.exists (fun (_, l) -> match l.term with G.Name n -> Simplify.occurrences n (value ctx rhs) > 0 | _ -> false) ctx.locals) ->
           (* A temporary that holds a value, such as the result of a test
              of a feature, stands for the value itself; one of Sail's own
              that holds a value read from a variable, such as a field of a
              register value, is a variable of its own. *)
           continue (bind_term ctx (string_of_id (Option.get (bound_id bound))) (value ctx rhs) None) body
       | None ->
           let storage = expression_storage ctx rhs in
           let p, inner = pattern ?storage { ctx with renames = tuple_names ctx bound body @ ctx.renames } bound in
           let rhs_ctx = { ctx with renames = returned_names bound rhs @ ctx.renames } in
           (* A number bound to an integer variable is an integer, and one
              bound to a natural variable, as of a set type such as
              [{16, 32, 64}], a natural. An integer that the translation
              knows to be natural, which Sail's type may not say, is marked
              so, and its uses as a bit position or bound are its
              magnitude. *)
           let local = Option.bind (bound_id bound) (fun id -> List.assoc_opt (string_of_id id) inner.locals) in
           let number =
             match local with
             | Some { kind = Some kind; _ } when is_integer (env_of rhs) (typ_of rhs) -> Some kind
             | _ -> None in
           let rhs_term, inner =
             match (bound_id bound, local, number) with
             | Some id, Some entry, Some kind ->
                 let numbered = numeric rhs_ctx rhs in
                 let inner =
                   if kind = Integer && snd numbered = Natural && not (effectful rhs) then
                     let sail = string_of_id id in
                     { inner with locals = (sail, { entry with nonnegative = true }) :: List.remove_assoc sail inner.locals }
                   else inner in
                 (coerce kind numbered, inner)
             | _ ->
                 let term = value rhs_ctx rhs in
                 let term = match p with
                   | G.Tuple_pattern _ -> ascribe_tuple_subranges (env_of rhs) (typ_of rhs) term
                   | _ -> term in
                 (* Sail can narrow an assignment's value under a branch
                    test while keeping the variable's declared width. *)
                 let term =
                   match bound with
                   | P_aux (pattern, annot) when (has_annotation bound || Types.has_dynamic_widths ())
                                               && Option.is_some (bound_id bound) ->
                       let wanted = match pattern with
                         | P_typ (typ, _) -> typ
                         | _ -> Type_check.typ_of_annot annot in
                       let env = env_of rhs in
                       (match word_width env wanted, word_width env (typ_of rhs) with
                        | Some target, Some source when Types.is_dynamic target <> Types.is_dynamic source ->
                            conform wanted rhs term
                        | Some target, Some source when has_annotation bound && not (Types.is_dynamic target)
                                                        && not (Types.is_bounded target || Types.is_bounded source)
                                                        && not (Types.same_carrier target source) ->
                            G.Ascription (conform wanted rhs term, Types.typ wanted)
                        | _ -> term)
                   | _ -> term in
                 (term, inner) in
           let body_term = continue (sized_by inner bound rhs) body in
           (* A word whose type neither Sail's annotation nor its uses
              fix, as a [split_vec] that is only sliced, is ascribed; a
              number is ascribed its variable's kind. *)
           let rhs_term =
             match number with
             | Some kind when has_annotation bound && ambiguous rhs_term ->
                 G.Ascription (rhs_term, Types.typ (if kind = Natural then nat_typ else int_typ))
             | Some kind when open_numeric_carrier ~power_base_only:true rhs_term &&
                              (match p with
                               | G.Variable name ->
                                   let tests = literal_case_uses name body_term in
                                   tests > 0 && tests = Simplify.occurrences name body_term
                               | _ -> false) ->
                 G.Ascription (rhs_term, Types.typ (if kind = Natural then nat_typ else int_typ))
             | Some _ -> rhs_term
             | None ->
                 let rhs_term = ascribe_real rhs rhs_term in
                 if not (ambiguous rhs_term) then rhs_term else
                 let fixed_word = match word_width (env_of rhs) (typ_of rhs) with
                   | Some (Nexp_aux (Nexp_constant width, _)) -> Big_int.greater width Big_int.zero
                   | _ -> false in
                 let width_changing = match rhs_term with
                   | G.Subrange _ | G.Apply (G.Library ("resize" | "signed_resize"), _) -> true
                   | _ -> false in
                 if has_annotation bound || ((ctx.early || ctx.escaping || width_changing) && fixed_word)
                    || (match p with G.Variable name -> open_word_width name body_term | _ -> false)
                 then G.Ascription (rhs_term, Types.typ (typ_of rhs)) else rhs_term in
           (* [()] bound to no name, as the value of a pure [unit] call,
              leaves the body as it is. *)
           if p = G.Wildcard && rhs_term = G.Literal "()" then body_term
           else if (match p with G.Variable name -> Simplify.occurrences name body_term = 0 | _ -> false)
                   && not (effectful rhs || returns_early rhs) then body_term
           else if binding_pattern p then begin
             use "let";
             G.Let (p, rhs_term, body_term)
           end else G.Case (rhs_term, [p, body_term])) in
      attempt true

(* A [let] that only renames a variable, which the body may use under
   either name. *)
and alias ctx bound rhs =
  let rec target (E_aux (aux, _)) = match aux with E_id other -> Some other | E_typ (_, inner) -> target inner | _ -> None in
  let rec field_read (E_aux (aux, _)) =
    match aux with
    | E_field (E_aux (E_id record, _), _) -> List.mem_assoc (string_of_id record) ctx.locals
    | E_typ (_, inner) -> field_read inner
    | _ -> false in
  (* The width a bound variable gives, as ['msb] of [let 'msb = msb]. *)
  let rec width_kid (P_aux (aux, annot)) =
    match aux with
    | P_var (_, TP_aux (TP_var kid, _)) -> Some kid
    | P_var (inner, _) | P_typ (_, inner) -> width_kid inner
    | P_id _ ->
        (match Type_check.destruct_atom_nexp (Type_check.env_of_annot annot) (Type_check.typ_of_annot annot) with
         | Some (Nexp_aux (Nexp_var kid, _)) -> Some kid
         | _ -> None)
    | _ -> None in
  match (bound_id bound, target rhs) with
  | Some id, Some other when List.mem_assoc (string_of_id other) ctx.locals ->
      let env = Type_check.env_of_pat bound and typ = Type_check.typ_of_pat bound in
      (* An explicitly typed alias can change the numeric carrier, as when
         an integer loop variable is initialized with a natural value. *)
      if has_annotation bound && is_integer env typ
         && snd (numeric ctx rhs) <> kind_of_typ env typ then None
      else
        let local = List.assoc (string_of_id other) ctx.locals in
        let inner = bind_term ctx (string_of_id id) local.term local.kind in
        Some (match width_kid bound with Some kid -> with_size inner (string_of_id id) kid | None -> inner)
  | Some id, _ when string_of_id id = "?" && field_read rhs ->
      Some (bind_term ctx "?" (value ctx rhs) None)
  | _ -> None

and bit_as_word ctx exp =
  match exp with
  | E_aux (E_app (f, _), _) when direct_call f -> G.Ascription (value ctx exp, Types.word_type "1")
  | E_aux (E_app (f, [word; index]), _) when List.mem (string_of_id f) ["bitvector_access"; "vector_access"] ->
      let i = natural ctx index in
      use "subrange";
      G.Ascription (G.Subrange (ascribe word (value ctx word), i, i), Types.word_type "1")
  (* A digit of an integer, a one-digit word. *)
  | E_aux (E_app (f, [_; _]), _) when string_of_id f = "integer_access" ->
      (match value ctx exp with
       | G.Ascription _ as digit -> digit
       | digit -> G.Ascription (digit, Types.word_type "1"))
  | E_aux (E_id bit, _) when string_of_id bit = "bitzero" -> bits_literal "0"
  | E_aux (E_id bit, _) when string_of_id bit = "bitone" -> bits_literal "1"
  (* Sail bits are already represented by one-digit words, including a
     local bit that was computed before it is wrapped in a vector. *)
  | E_aux (E_id bit, _) when Option.is_some (local_entry ctx (string_of_id bit))
      && Types.is_bit (Type_check.Env.expand_synonyms (env_of exp) (typ_of exp)) -> value ctx exp
  | _ -> unsupported "the bit %s" (string_of_exp exp)

(* In Sail's decreasing order the first list entry has the highest vector
   index. The little-endian helpers put the low byte at index zero, so the
   translated list holds its high byte first. *)
and byte_conversion ctx exp f arguments =
  let env = env_of exp in
  let name = string_of_id f in
  let encode = name = "to_bytes_le" in
  let reviewed =
    (match Type_check.Env.get_default_order_opt env with Some (Ord_aux (Ord_dec, _)) -> true | _ -> false)
    && not (Type_check.Env.is_extern f env "lem")
    && (match Type_check.Env.get_val_spec f env with
        | quantifier, Typ_aux (Typ_fn (formals, result), _) ->
            (match quant_split quantifier with
             | [index], constraints when unaux_kind (kopt_kind index) = K_int ->
                 let index = string_of_kid (kopt_kid index) in
                 let positive = index ^ " > 0" in
                 let nonnegative = index ^ " >= 0" in
                 let constraints = List.map string_of_n_constraint (List.concat_map constraint_conj constraints) in
                 let count = "implicit(" ^ index ^ ")" in
                 let word = "bitvector((8 * " ^ index ^ "))" in
                 let bytes = "vector(" ^ index ^ ", bitvector(8))" in
                 let expected = if encode then [count; word], bytes else [count; bytes], word in
                 List.mem positive constraints
                 && List.for_all (fun constraint_ -> List.mem constraint_ [positive; nonnegative]) constraints
                 && (List.map string_of_typ formals, string_of_typ result) = expected
             | _ -> false)
        | _ | (exception Type_error.Type_error _) -> false) in
  match arguments with
  | [count; payload] when reviewed && not (effectful count || returns_early count) ->
      if encode && is_bounded payload then begin
        (* Select the low bytes before restoring decreasing vector order. *)
        use "little endian";
        let order = G.Name (Library.name "little endian") in
        let bytes = library "endian_bytes" [order; ascribe payload (value ctx payload)] in
        library "reverse" [library "take" [natural ctx count; bytes]]
      end else begin
        use "big endian";
        let order = G.Name (Library.name "big endian") in
        if encode then library "endian_bytes" [order; ascribe payload (value ctx payload)]
        else G.Ascription (library "endian_word" [order; value ctx payload], Types.typ (typ_of exp))
      end
  | _ -> unsupported "the byte conversion %s without the reviewed decreasing-order Sail signature" name

and vector_replicate ctx exp count entry =
  match Type_check.Env.expand_synonyms (env_of exp) (typ_of exp) with
  | Typ_aux (Typ_app (id, [_; A_aux (A_typ element, _)]), _) when string_of_id id = "vector" ->
      library "replicate" [natural ctx count; value_at ctx element entry]
  | _ -> unsupported "a vector initializer without a vector result type"

and application ctx exp f arguments =
  let env = env_of exp in
  let typ = typ_of exp in
  match widened_subrange exp with
  | Some (word, high, low) ->
      use "subrange";
      G.Ascription (G.Subrange (ascribe word (value ctx word), natural ctx high, natural ctx low), Types.typ typ)
  | None ->
  match extended_ones exp with
  | Some count -> G.Ascription (library "mask" [natural ctx count], Types.typ typ)
  | None ->
  match (string_of_id f, arguments) with
  | _ when direct_call f -> model_call ctx exp f arguments
  | _ when Type_check.Env.is_union_constructor f env -> model_call ctx exp f arguments
  | _ when is_dynamic exp || List.exists is_dynamic arguments ->
      dynamic_application ctx exp f arguments
  | name, _ when implements_external name && Library.has ("sail pure correspondence " ^ name) ->
      let _, signature = Type_check.Env.get_val_spec f env in
      let rec storage (E_aux (aux, _) as argument) =
        match aux with
        | E_id id ->
            (match Type_check.Env.lookup_id id (env_of argument) with
             | Local (_, typ) -> typ
             | _ -> typ_of argument)
        | E_typ (_, inner) -> storage inner
        | _ -> typ_of argument in
      let passed = match signature with
        | Typ_aux (Typ_fn (formals, _), _) when List.length formals = List.length arguments ->
            List.map2 (fun formal argument ->
              let argument_env = env_of argument in
              let term = conform_type argument_env formal (storage argument) (value ctx argument) in
              (* A monomorphic Sail external can correspond to a polymorphic
                 library function. Fix the carrier of any resulting resize
                 to the checked formal type before calling it. *)
              if ambiguous term then G.Ascription (term, Types.typ formal) else term)
              formals arguments
        | _ -> List.map (fun argument -> ascribe argument (value ctx argument)) arguments in
      library ("sail pure correspondence " ^ name) passed
  | ("parse_hex_bits" | "valid_hex_bits" as name), [width; text] ->
      if not (implements_external name) then
        unsupported "hexadecimal input without the reviewed OCaml Sail binding and --graded-hex-input ocaml";
      let parsed = library name [natural ctx width; value ctx text] in
      if name = "valid_hex_bits" then parsed else ascribe exp (library "from_natural" [parsed])
  | "bits_str", [word] ->
      let width, bits = match formatted_extension exp with
        | Some (bits, count) -> natural ctx count, bits
        | None -> word_size ctx word, word in
      library "show_bits" [width; library "unsigned" [ascribe bits (value ctx bits)]]
  | "vector_init", [count; entry] -> vector_replicate ctx exp count entry
  (* These operations are polymorphic in the entry type. A bounded word
     remains in its carrier when stored or retrieved as an entry. *)
  | "plain_vector_access", [vector; index] ->
      let storage = Type_check.destruct_vector env (typ_of vector) in
      let entry = match List.find_opt (fun (access, _) -> access == exp) ctx.entries with
        | Some (_, name) -> name
        | None ->
           (match storage with
           | Some (length, _)
             when (try
                     proves_numeric_type env (typ_of index) (fun position ->
                       nc_and (nc_lteq (nint 0) position) (nc_lt position length))
                   with Type_error.Type_error _ -> false) ->
               let padding =
                 match word_width env typ, Type_check.destruct_vector env typ with
                 | Some _, _ -> word_zero ()
                 | None, Some _ -> G.List []
                 | None, None -> unsupported "a pure vector read without a word or vector result" in
               (* The source index is in range, so the padding only supplies
                  an inhabitant of the element type. *)
               library "padded_nth" [padding; library "reverse" [value ctx vector]; natural ctx index]
           | _ -> unsupported "a pure vector read without a proved in-range index") in
      (* Sail can refine the width of an entry inside a branch without
         narrowing the vector's holding type. Select the proved width when
         the caller uses the entry. *)
      (match storage with
       | Some (_, element) when Option.is_some (word_width env element)
                             && Option.is_some (word_width env typ)
                             && Types.typ element <> Types.typ typ ->
           resize_to (Types.typ typ) entry
       | _ -> entry)
  | "plain_vector_update", [vector; index; entry] ->
      let stored = match Type_check.destruct_vector env (typ_of vector) with
        | Some (_, element) -> value_at ctx element entry
        | None -> value ctx entry in
      library "vector_update" [value ctx vector; natural ctx index; stored]
  | ("to_bytes_le" | "from_bytes_le"), _ -> byte_conversion ctx exp f arguments
  (* The fold carries the holding word unchanged between steps. Its body
     lowers each operation at that operation's effective width. *)
  | "foreach#", _ -> Control_flow.foreach translation ctx ~monadic:false arguments
  | _ when is_bounded exp || List.exists is_bounded arguments -> bounded_application ctx exp f arguments
  (* Sail's reviewed Lem string bindings append character sequences. *)
  | ("append_str" | "concat_str" | "string_append"), [l; r] ->
      infix "string append" G.list_append (value ctx l) (value ctx r)
  | "string_take", [text; count] when implements_external "string_take" ->
      library "take" [natural ctx count; value ctx text]
  | "string_drop", [text; count] when implements_external "string_drop" ->
      library "drop" [natural ctx count; value ctx text]
  | "sys_enable_experimental_extensions", [argument]
    when Option.is_some !experimental_extensions && not (effectful argument || returns_early argument) ->
      fst (literal (mk_lit (if Option.get !experimental_extensions then L_true else L_false)))
  | ("dec_str" | "DecStr"), [number] ->
      let integer = coerce Integer (numeric ctx number) in
      library "show_decimal" [library "decimal" [integer; G.Literal "0"]]
  | (("hex_str" | "hex_str_upper") as name), [number] ->
      use "boolean";
      let uppercase = G.Name (if name = "hex_str_upper" then "True" else "False") in
      library "show_hex_integer" [uppercase; coerce Integer (numeric ctx number)]
  (* Booleans. *)
  | "not_bool", [x] -> negated (value ctx x)
  | "and_bool", [l; r] -> infix "and" G.conjunction (value ctx l) (value ctx r)
  | "or_bool", [l; r] -> infix "or" G.disjunction (value ctx l) (value ctx r)
  (* Integers. *)
  | "eq_int", [l; r] -> comparison ctx G.equal l r
  | "neq_int", [l; r] -> comparison ctx G.unequal l r
  | "lt_int", [l; r] -> comparison ctx G.less l r
  | "lteq_int", [l; r] -> comparison ctx G.less_equal l r
  | "gt_int", [l; r] -> comparison ctx G.less r l
  | "gteq_int", [l; r] -> comparison ctx G.less_equal r l
  (* Reals, which are rationals. *)
  | "eq_real", [l; r] -> infix "real equal" G.equal (value ctx l) (value ctx r)
  | "lt_real", [l; r] -> infix "real less" G.less (value ctx l) (value ctx r)
  | "lteq_real", [l; r] -> infix "real less_equal" G.less_equal (value ctx l) (value ctx r)
  | "gt_real", [l; r] -> infix "real less" G.less (value ctx r) (value ctx l)
  | "gteq_real", [l; r] -> infix "real less_equal" G.less_equal (value ctx r) (value ctx l)
  | "add_real", [l; r] -> infix "real plus" G.plus (value ctx l) (value ctx r)
  | "sub_real", [l; r] -> infix "real minus" G.minus (value ctx l) (value ctx r)
  | "mult_real", [l; r] -> infix "real times" G.times (value ctx l) (value ctx r)
  | "div_real", [l; r] -> infix "real divide" G.fraction (value ctx l) (value ctx r)
  | "neg_real", [x] -> use "real negate"; G.Prefix (Library.name "real negate", 10, value ctx x)
  | "abs_real", [x] -> library "real absolute" [value ctx x]
  | "to_real", [i] -> library "to_real" [coerce Integer (numeric ctx i)]
  | "floor", [x] -> library "floor" [ascribe_real x (value ctx x)]
  | "ceil", [x] -> library "ceiling" [ascribe_real x (value ctx x)]
  | "pow_real", [x; n] -> library "real power" [value ctx x; coerce Integer (numeric ctx n)]
  | "sqrt", [x] when implements_external "sqrt" ->
      library "rational square root" [value ctx x]
  | "sqrt", [_] when !ocaml_rational_square_root ->
      unsupported "the square root of a real without the reviewed pure sqrt_real binding and signature"
  | "sqrt", [_] ->
      unsupported "the square root of a real (sqrt_real): select the reviewed OCaml rational implementation with --graded-square-root ocaml-rational"
  (* Equality of words and of everything else. *)
  | ("eq_bits" | "eq_bit"), [l; r] -> word_comparison ctx ~equal:true l r
  | ("neq_bits" | "neq_bit"), [l; r] -> word_comparison ctx ~equal:false l r
  (* Truth values are compared by their own equality test. *)
  | ("eq_bool" | "eq_anything" | "eq_any"), [l; r] when is_boolean (env_of l) (typ_of l) ->
      boolean_equal (value ctx l) (value ctx r)
  | ("neq_bool" | "neq_anything" | "neq_any"), [l; r] when is_boolean (env_of l) (typ_of l) ->
      infix "boolean unequal" G.unequal (value ctx l) (value ctx r)
  | (("eq_anything" | "eq_any" | "neq_anything" | "neq_any") as operator), [l; r] ->
      if register_payload l <> None then
        unsupported "equality of register references, whose lenses do not carry register identity";
      let equality = operator = "eq_anything" || operator = "eq_any" in
      let comparison_operand exp =
        let term = value ctx exp in
        let rec constructor (E_aux (aux, _)) =
          match aux with
          | E_typ (_, inner) -> constructor inner
          | E_id id when local_entry ctx (string_of_id id) = None ->
              Hashtbl.find_opt constant_constructors (string_of_id id)
          | _ -> None in
        match constructor exp with Some name -> G.Name name | None -> term in
      let left = comparison_operand l and right = comparison_operand r in
      let absent exp term =
        match term, Type_check.Env.expand_synonyms (env_of exp) (typ_of exp) with
        | G.Name name, Typ_aux (Typ_app (id, [_]), _) when string_of_id id = "option" ->
            name = constructor_name "None"
        | _ -> false in
      if absent l left then option_test ~present:(not equality) right
      else if absent r right then option_test ~present:(not equality) left
      else
        let list_empty subject =
          use "list";
          use "boolean";
          let truth value = G.Name (if value then "True" else "False") in
          G.Case (subject, [G.List_nil_pattern, truth equality;
            G.List_cons_pattern (G.Wildcard, G.Wildcard), truth (not equality)]) in
        (match left, right with
         | G.List [], subject | subject, G.List [] -> list_empty subject
         | _ ->
             let typ = typ_of l in
             let expanded = Type_check.Env.expand_synonyms (env_of l) typ in
             (match expanded with
              | Typ_aux (Typ_app (id, [_]), _) when string_of_id id = "option" -> Types.require_equality expanded
              | _ when Ast_compare.KOptSet.exists is_typ_kopt (kopts_of_typ typ) -> Types.require_equality typ
              | _ -> ());
             if equality then equal left right else unequal left right)
  (* Strings, compared character by character. *)
  | "eq_string", [l; r] -> infix "string equal" G.equal (value ctx l) (value ctx r)
  (* Bit vectors. *)
  | "not_vec", [x] -> word_not (value ctx x)
  | "and_vec", [l; r] -> infix "word and" G.bit_and (value ctx l) (value ctx r)
  | "or_vec", [l; r] -> infix "word or" G.bit_or (value ctx l) (value ctx r)
  | "xor_vec", [l; r] -> infix "word xor" G.bit_xor (value ctx l) (value ctx r)
  | "add_bits", [l; r] -> infix "word plus" G.plus (value ctx l) (value ctx r)
  | ("sub_bits" | "sub_vec"), [l; r] -> infix "word minus" G.minus (value ctx l) (value ctx r)
  | "add_bits_int", [x; i] -> word_integer_arithmetic ctx "word plus" G.plus x i
  | ("sub_bits_int" | "sub_vec_int"), [x; i] -> word_integer_arithmetic ctx "word minus" G.minus x i
  | "shift_bits_left", [x; n] -> shift_by_word ctx "shift left" G.shift_left x n
  | "shift_bits_right", [x; n] -> shift_by_word ctx "shift right" G.shift_right x n
  | "sail_shiftleft", [x; n] -> word_shift ctx "shift left" G.shift_left x n
  | "sail_shiftright", [x; n] -> word_shift ctx "shift right" G.shift_right x n
  | "sail_arith_shiftright", [x; n] -> word_shift ctx "arithmetic shift right" G.arithmetic_shift_right x n
  | ("Zeros" | "sail_zeros"), _ -> G.Ascription (word_zero (), Types.typ typ)
  | ("Ones" | "sail_ones"), _ ->
      G.Ascription (word_not (word_zero ()), Types.typ typ)
  | "IsZero", [x] -> word_equal (value ctx x) (word_zero ())
  (* The mono-rewrites' tests that the digits from [high] down to [low]
     are clear or set, by the mask of those digits. *)
  | "is_zero_subrange", [x; high; low] ->
      subrange_test ctx ~ones:false x high low
  | "is_ones_subrange", [x; high; low] ->
      subrange_test ctx ~ones:true x high low
  (* The bytes of a word in the opposite order. *)
  | "reverse_endianness", [x] -> library "reverse_bytes" [value ctx x]
  | "is_some", [x] -> option_test ~present:true (value ctx x)
  | "is_none", [x] -> option_test ~present:false (value ctx x)
  (* Sail's [set_slice_bits(n, m, out, start, v)], with Lem's semantics
     [update_subrange_vec_dec out (start + m - 1) start v]: the digits of
     [out] from [start] up replaced by the [m] digits of [v]. *)
  | "set_slice_bits", ([_; m; x; start; v] | [m; x; start; v]) ->
      let low = natural ctx start in
      use "subrange update";
      G.Subrange_update (ascribe x (value ctx x), natural_difference (natural_sum low (natural ctx m)) (G.Literal "1"), low, ascribe v (value ctx v))
  (* The digit of a one-digit word, which is that word. *)
  | "Bit", [x] -> value ctx x
  | ("ZeroExtend" | "ZeroExtend0" | "sail_zero_extend"), x :: _ | "ZeroExtend1", [_; x] ->
      library "resize" [ascribe x (unresized ctx x)]
  | ("SignExtend" | "SignExtend0" | "sail_sign_extend"), x :: _ | "SignExtend1", [_; x] ->
      library "signed_resize" [ascribe x (value ctx x)]
  | "truncate", [x; width] | "sail_mask", [width; x]
    when not (effectful width || returns_early width) ->
      library "resize" [ascribe x (value ctx x)]
  | "subrange_bits", [x; high; low] ->
      let word = ascribe x (value ctx x) in
      if whole_slice env typ high low then library "resize" [word]
      else (use "subrange"; G.Subrange (word, natural ctx high, natural ctx low))
  | "bitvector_access", [_; _] -> bit_as_word ctx exp
  | "update_subrange_bits", [x; high; low; v] ->
      use "subrange update"; G.Subrange_update (ascribe x (value ctx x), natural ctx high, natural ctx low, ascribe v (value ctx v))
  | "bitvector_update", [x; index; b] ->
      (* A digit of a word set to a bit, which is a truth value. *)
      use "bit update"; G.Bit_update (value ctx x, natural ctx index, bit_value ctx b)
  | "bitvector_concat", [l; r] -> concatenation ctx env typ l r
  (* The digits of a word from a position, as many as the result has, and
     a word's digits repeated to the width of the result. *)
  | "slice", [x; low; _] -> library "slice" [position ctx low; ascribe x (value ctx x)]
  | "replicate_bits", [x; _] -> library "repeat_digits" [ascribe x (value ctx x)]
  (* The digits of an integer from a position, in two's complement: the
     prelude's [Slice_int(i, l, n)] is [get_slice_int(n, i, l)]. *)
  | ("get_slice_int", [count; i; low]) | ("Slice_int", [i; low; count]) ->
      let digits () =
        (* The result type names the width after a signature has solved
           for a bound such as [hi] in [hi - lo + 1]. *)
        match word_width env typ with
        | Some width -> (try size ctx env width with Unsupported _ -> natural ctx count)
        | None -> natural ctx count in
      ascribe exp (integer_slice ctx i low digits)
  | "integer_subrange", [i; high; low] -> integer_digits ctx env typ i high low
  (* A digit of an integer: the prelude's [integer_access(i, n)] is the
     one digit of [integer_subrange(i, n, n)]. *)
  | "integer_access", [i; position] -> integer_digits ctx env typ i position position
  (* Fields of register layouts; a field of one digit is a truth value,
     made a word where Sail uses it as one. *)
  | getter, [x] when Option.is_some (Types.field_accessor getter) ->
      let accessor = Option.get (Types.field_accessor getter) in
      let read = G.Apply (G.Name accessor, [value ctx x]) in
      if Types.boolean_accessor accessor then as_word read else read
  (* A register layout is a word: Sail's [Mk_T] is the word itself, and
     its updater of a field replaces the field's digits. *)
  | maker, [x] when String.starts_with ~prefix:"Mk_" maker && Types.is_layout (String.sub maker 3 (String.length maker - 3)) ->
      value ctx x
  | updater, [x; v] when Option.is_some (Types.field_updater updater) ->
      let ranges = Option.get (Types.field_updater updater) in
      use "subrange update";
      (match ranges with
       | [(high, low)] ->
           let v = if high = low && is_boolean (env_of v) (typ_of v) then as_word (value ctx v) else ascribe v (value ctx v) in
           G.Subrange_update (value ctx x, G.Literal (string_of_int high), G.Literal (string_of_int low), v)
       | _ ->
           use "subrange";
           use "let";
           let width (high, low) = Z.(add (sub (of_int high) (of_int low)) one) in
           let total = List.fold_left (fun n range -> Z.add n (width range)) Z.zero ranges in
           let base_name = fresh ctx ~uses:[x; v] "field_base" in
           let name = fresh ctx ~uses:[x; v] "field_value" in
           let result, _ = List.fold_left (fun (base, offset) ((high, low) as range) ->
             let len = width range in
             let upper = Z.pred offset and lower = Z.sub offset len in
             let part = G.Ascription (G.Subrange (G.Name name, G.Literal (Z.to_string upper), G.Literal (Z.to_string lower)), Types.word_type (Z.to_string len)) in
             (G.Subrange_update (base, G.Literal (string_of_int high), G.Literal (string_of_int low), part), lower))
             (G.Name base_name, total) ranges in
           G.Let (G.Variable base_name, value ctx x,
             G.Let (G.Variable name, ascribe v (value ctx v), result)))
  (* Model functions. *)
  | _ -> model_call ctx exp f arguments

(* The digits [high] down to [low] of an integer, in two's complement, as
   a word. *)
and integer_digits ctx env typ i high low =
  if !lem_integer_slices && not (nonnegative ctx low) then
    let count, word_type =
      match word_width env typ with
      | Some width -> size ctx env width, Types.typ typ
      | None when Types.is_bit typ -> G.Literal "1", Types.word_type "1"
      | None -> unsupported "an integer slice without a bit or word result" in
    G.Ascription (signed_integer_slice ctx count i low, word_type)
  else
    let number = numeric ctx i in
    let converted =
      match snd number with
      | Natural -> library "from_natural" [fst number]
      | Integer -> library "of_int" [fst number] in
    (* The number is made a word just wide enough for the digits taken, so
       that its width is fixed. *)
    let high_term = natural ctx high and low_term = natural ctx low in
    let width = match high_term with G.Literal h -> Constant_arithmetic.add h "1" | _ -> None in
    match (width, low_term) with
    | Some width, G.Literal "0" -> G.Ascription (converted, Types.word_type width)
    | Some width, _ ->
        use "subrange";
        G.Subrange (G.Ascription (converted, Types.word_type width), high_term, low_term)
    | _ when whole_slice env typ high low -> converted
    | _ -> use "subrange"; G.Subrange (converted, high_term, low_term)

and signed_integer_slice ctx count i low =
  library "lem integer slice" [count; coerce Integer (numeric ctx i); coerce Integer (numeric ctx low)]

(* The digits of an integer from a position, in two's complement, as many
   as the word that holds them has. *)
and integer_slice ctx i low count =
  if !lem_integer_slices && not (nonnegative ctx low) then
    signed_integer_slice ctx (count ()) i low
  else
    let number = numeric ctx i in
    let shifted = match natural ctx low with G.Literal "0" -> number | _ -> floored_divide number (two_to ctx low, Natural) in
    match snd shifted with
    | Natural -> library "from_natural" [fst shifted]
    | Integer -> library "of_int" [fst shifted]

(* An operation whose value carries its width. Coerce between words and
   bitvectors only at a checked width or an explicit source resize. *)
and dynamic_application ctx exp f arguments =
  let encode value = library "make runtime bitvector" [dynamic_digits ctx exp; value] in
  let bitvector x =
    if is_dynamic x then value ctx x
    else library "runtime bitvector of word" [ascribe x (value ctx x)] in
  let at_result term =
    if is_dynamic exp then term
    else G.Ascription (library "word of runtime bitvector" [term], Types.typ (typ_of exp)) in
  let integer_slice count i low =
    if not (!lem_integer_slices || nonnegative ctx low) then
      unsupported "an integer slice with a possibly negative start and no selected slice correspondence";
    at_result (library "runtime bitvector integer slice"
      [count; coerce Integer (numeric ctx i); coerce Integer (numeric ctx low)]) in
  match string_of_id f, arguments with
  | name, _ when Hashtbl.mem lem_diagnostic_externals name ->
      model_call ctx exp f arguments
  | ("Zeros" | "sail_zeros"), _ -> encode (G.Literal "0")
  | ("Ones" | "sail_ones"), _ ->
      use "boolean";
      library "runtime bitvector fill" [dynamic_digits ctx exp; G.Name "True"]
  | ("eq_bits" | "eq_any" | "eq_anything"), [a; b] ->
      infix "natural equal" G.equal (unsigned_word ctx a) (unsigned_word ctx b)
  | ("neq_bits" | "neq_any" | "neq_anything"), [a; b] ->
      infix "natural unequal" G.unequal (unsigned_word ctx a) (unsigned_word ctx b)
  | "add_bits", [a; b] ->
      at_result (infix "runtime bitvector add" G.plus (bitvector a) (bitvector b))
  | "and_vec", [a; b] ->
      at_result (infix "runtime bitvector and" G.bit_and (bitvector a) (bitvector b))
  | "not_vec", [x] ->
      use "runtime bitvector not";
      at_result (G.Prefix (Library.name "runtime bitvector not", 10, bitvector x))
  | "or_vec", [a; b] ->
      at_result (infix "runtime bitvector or" G.bit_or (bitvector a) (bitvector b))
  | "sail_shiftleft", [x; count] ->
      at_result (infix "runtime bitvector shift left" G.shift_left (bitvector x) (position ctx count))
  | "sail_shiftright", [x; count] ->
      at_result (infix "runtime bitvector shift right" G.shift_right (bitvector x) (position ctx count))
  | ("ZeroExtend" | "ZeroExtend0" | "sail_zero_extend"), x :: _
  | "ZeroExtend1", [_; x] ->
      if is_dynamic exp then encode (unsigned_word ctx x)
      else G.Ascription (library "word of runtime bitvector" [value ctx x], Types.typ (typ_of exp))
  | "subrange_bits", [x; high; low] ->
      at_result (library "runtime bitvector subrange" [bitvector x; natural ctx high; natural ctx low])
  | "update_subrange_bits", [x; high; low; replacement] ->
      at_result (library "runtime bitvector subrange update"
        [bitvector x; natural ctx high; natural ctx low; bitvector replacement])
  | "bitvector_concat", [high; low] ->
      at_result (library "runtime bitvector concatenate" [bitvector high; bitvector low])
  | "replicate_bits", [x; count] ->
      at_result (library "runtime bitvector repeat" [natural ctx count; bitvector x])
  | "reverse_endianness", [x] ->
      at_result (library "runtime bitvector reverse bytes" [bitvector x])
  | ("get_slice_int", [count; i; low]) | ("Slice_int", [i; low; count]) ->
      integer_slice (natural ctx count) i low
  | "integer_subrange", [i; _; low] ->
      integer_slice (dynamic_digits ctx exp) i low
  | name, _ -> unsupported "%s on a bitvector of runtime width" name

(* An operation on words one of which has a width bounded at run time,
   held in a word of the bound of the declaration's widths with its digits
   from its own width up clear ({!Types.bound_widths}). Only these
   operations are translated for such words: those that keep the digits
   clear as they stand, as the bitwise conjunction, the shift right and
   the reads and updates of digits below the width do, those that are made
   to, by clearing the digits that a result would set from its width up
   ([NOT x] is [NOT x AND mask w], and the digits of an integer likewise),
   and those that read a word at its own width ([SignExtend(x, n)] is
   [sign_extend_from w x] at the width [n], and [replicate_bits(x, k)] is
   [repeat_digits_from w x], cleared from its width up when that is
   bounded too).
   Calls are {!bounded_call}s. Any other operation on such a word is
   refused. *)
and bounded_application ctx exp f arguments =
  let typ = typ_of exp in
  let digits = digits ctx in
  let clear term = infix "word and" G.bit_and term (library "mask" [digits exp]) in
  let clear_bounded term = if is_bounded exp then clear term else term in
  match (string_of_id f, arguments) with
  | ("eq_bits" | "eq_bit"), [l; r] -> word_comparison ctx ~equal:true l r
  | ("neq_bits" | "neq_bit"), [l; r] -> word_comparison ctx ~equal:false l r
  | "and_vec", [l; r] -> infix "word and" G.bit_and (value ctx l) (value ctx r)
  | "or_vec", [l; r] -> infix "word or" G.bit_or (value ctx l) (value ctx r)
  | "xor_vec", [l; r] -> infix "word xor" G.bit_xor (value ctx l) (value ctx r)
  | "not_vec", [x] -> clear (word_not (value ctx x))
  | "add_bits", [l; r] -> clear (infix "word plus" G.plus (value ctx l) (value ctx r))
  | "add_bits_int", [x; i] ->
      clear (word_integer_arithmetic ctx "word plus" G.plus x i)
  | ("sub_bits" | "sub_vec"), [l; r] -> clear (infix "word minus" G.minus (value ctx l) (value ctx r))
  | ("sub_bits_int" | "sub_vec_int"), [x; i] ->
      clear (word_integer_arithmetic ctx "word minus" G.minus x i)
  | "shift_bits_left", [x; n] -> clear_bounded (shift_by_word ctx "shift left" G.shift_left x n)
  | "shift_bits_right", [x; n] -> shift_by_word ctx "shift right" G.shift_right x n
  | "sail_shiftleft", [x; n] -> clear (word_shift ctx "shift left" G.shift_left x n)
  | "sail_shiftright", [x; n] -> word_shift ctx "shift right" G.shift_right x n
  | ("Zeros" | "sail_zeros"), _ -> G.Ascription (word_zero (), Types.typ typ)
  | ("Ones" | "sail_ones"), _ -> G.Ascription (library "mask" [digits exp], Types.typ typ)
  | "IsZero", [x] -> word_equal (value ctx x) (word_zero ())
  | "is_zero_subrange", [x; high; low] -> subrange_test ctx ~ones:false x high low
  | "is_ones_subrange", [x; high; low] -> subrange_test ctx ~ones:true x high low
  | "Bit", [x] -> value ctx x
  | ("ZeroExtend" | "ZeroExtend0" | "sail_zero_extend"), x :: _ | "ZeroExtend1", [_; x] -> held ctx x typ
  | "truncate", [x; width] | "sail_mask", [width; x]
    when not (effectful width || returns_early width) ->
      let word = ascribe x (value ctx x) in
      let target = Types.typ typ in
      let word = if Types.typ (typ_of x) = target then word
        else G.Ascription (library "resize" [word], target) in
      clear_bounded word
  | ("SignExtend" | "SignExtend0" | "sail_sign_extend"), x :: _ | "SignExtend1", [_; x] ->
      let x_term = held ctx x typ in
      let x_term = if ambiguous x_term then G.Ascription (x_term, Types.typ typ) else x_term in
      clear_bounded (library "sign_extend_from" [digits x; x_term])
  | "subrange_bits", [x; high; low] -> use "subrange"; G.Subrange (ascribe x (value ctx x), natural ctx high, natural ctx low)
  | "bitvector_access", [_; _] -> bit_as_word ctx exp
  | "update_subrange_bits", [x; high; low; v] ->
      use "subrange update"; G.Subrange_update (value ctx x, natural ctx high, natural ctx low, ascribe v (value ctx v))
  | "bitvector_update", [x; index; b] -> use "bit update"; G.Bit_update (value ctx x, natural ctx index, bit_value ctx b)
  | "bitvector_concat", [l; r] -> bounded_concatenation ctx exp l r
  | "slice", [x; low; _] -> clear_bounded (library "slice" [position ctx low; ascribe x (value ctx x)])
  | ("get_slice_int", [_; i; low]) | ("Slice_int", [i; low; _]) | ("integer_subrange", [i; _; low]) ->
      clear (G.Ascription (integer_slice ctx i low (fun () -> digits exp), Types.typ typ))
  | "replicate_bits", [x; _] ->
      clear_bounded (G.Ascription (library "repeat_digits_from" [digits x; ascribe x (value ctx x)], Types.typ typ))
  | name, _ when (consult name; Hashtbl.mem callees name) -> model_call ctx exp f arguments
  | name, _ -> unsupported "%s of a word whose width is bounded at run time" name

(* The number of digits of a word or a bit, from its type; a word whose
   type does not give its width is refused. *)
and digits ctx e =
  if Types.is_bit (Type_check.Env.expand_synonyms (env_of e) (typ_of e)) then G.Literal "1"
  else
    match word_width (env_of e) (typ_of e) with
    | Some n -> size ctx (env_of e) n
    | None -> unsupported "the width of %s, which its type does not give" (string_of_exp e)

(* A word at the type [typ], resized to it unless the two are written
   alike. Sail proves that the type holds all of the word's digits, which
   are those below its own width, so the resize changes no digit. *)
and held ctx x typ =
  let term = ascribe x (value ctx x) in
  if Types.typ (typ_of x) = Types.typ typ then term else library "resize" [term]

(* A concatenation of words one of which has a width bounded at run time:
   each part, held in a word of the result's width, is shifted past the
   parts to its right, and the parts are combined by disjunction, since
   their digits do not overlap. Parts that are zero are left out. *)
and bounded_concatenation ctx exp left right =
  let target = Types.typ (typ_of exp) in
  let rec parts e =
    match e with
    | E_aux (E_app (f, [l; r]), _) when not (direct_call f) && string_of_id f = "bitvector_concat" -> parts l @ parts r
    | E_aux (E_typ (_, inner), _) -> parts inner
    | other -> [other] in
  let digits = digits ctx in
  let add a b =
    match (a, b) with
    | G.Literal "0", t | t, G.Literal "0" -> t
    | G.Literal x, G.Literal y ->
        (match Constant_arithmetic.add x y with
         | Some value -> G.Literal value
         | None -> infix "natural plus" G.plus a b)
    | _ -> infix "natural plus" G.plus a b in
  let rec zero (E_aux (aux, _)) =
    match aux with
    | E_app (f, _) -> not (direct_call f) && List.mem (string_of_id f) ["Zeros"; "sail_zeros"]
    | E_typ (_, inner) -> zero inner
    | _ -> false in
  let placed, _ =
    List.fold_right (fun part (placed, shift) ->
      let next = add shift (digits part) in
      if zero part then (placed, next)
      else
        let term = held ctx part (typ_of exp) in
        let shifted = match shift with G.Literal "0" -> term | _ -> infix "shift left" G.shift_left term shift in
        (shifted :: placed, next))
      (List.filter (fun part -> not (empty_concatenation_operand ~is_empty:empty_width part)) (parts left @ parts right))
      ([], G.Literal "0") in
  match placed with
  | [] -> G.Ascription (word_zero (), target)
  | first :: rest -> G.Ascription (List.fold_left (fun all t -> infix "word or" G.bit_or all t) first rest, target)


(* A comparison of words. Digits read as truth values are compared as
   truth values: [PSTATE.SM == 0b1] is [streaming_mode s], and a
   concatenation of such digits compared with a literal is the conjunction
   of the tests of its digits, [hcr_el2_nv h && notb (hcr_el2_nv1 h)] for
   [(HCR_EL2[NV] @ HCR_EL2[NV1]) == 0b10]. *)
and word_comparison ctx ~equal:is_equal l r =
  let compare a b =
    (* Two words whose widths neither fixes, such as a slice and a
       literal, are compared at the left one's width. *)
    let a = if ambiguous a && ambiguous b then ascribe l a else a in
    if is_equal then word_equal a b else infix "word unequal" G.unequal a b in
  let finish test = if is_equal then test else negated test in
  let source e = match bit_value ctx e with G.Apply (G.Library "word_boolean", _) -> None | b -> Some b in
  let rec parts exp =
    match exp with
    | E_aux (E_app (f, [a; b]), _) when not (direct_call f) && string_of_id f = "bitvector_concat" -> parts a @ parts b
    | E_aux (E_typ (_, inner), _) -> parts inner
    | other -> [other] in
  let is_digit e = Types.is_bit (Type_check.Env.expand_synonyms (env_of e) (typ_of e)) in
  let literal_bits e =
    match value ctx e with
    | G.Literal text -> (match literal_digits text with Some d -> Some d | None -> if text = "0" || text = "1" then Some text else None)
    | _ -> None in
  let pieces = parts l in
  match (pieces, literal_bits r) with
  | [single], _ when is_digit single && source single <> None ->
      let b = Option.get (source single) in
      (match bit_value ctx r with
       | G.Name "True" -> finish b
       | G.Name "False" -> finish (negated b)
       | other -> finish (boolean_equal b other))
  | _ :: _ :: _, Some digits
    when List.for_all is_digit pieces && List.exists (fun p -> source p <> None) pieces ->
      let digits = String.make (max 0 (List.length pieces - String.length digits)) '0' ^ digits in
      if String.length digits <> List.length pieces then compare (value ctx l) (value ctx r)
      else
        let test i piece =
          let set = digits.[i] = '1' in
          match source piece with
          | Some b -> if set then b else negated b
          | None -> word_equal (value ctx piece) (G.Literal (if set then "1" else "0")) in
        let tests = List.mapi test pieces in
        let conjunction = match List.rev tests with last :: earlier -> List.fold_left (fun rest t -> both t rest) last earlier | [] -> G.Name "True" in
        finish conjunction
  | _ -> compare (value ctx l) (value ctx r)

(* The widths at which a call of [sail] instantiates the callee's width
   variables, by the callee's own names for them: Sail renames a variable
   of the callee that the caller also binds, as ['fv12#N] for ['N]. *)
and instantiation call sail =
  match Type_check.instantiation_of call with
  | bindings ->
      Ast_compare.KBindings.fold (fun kid arg found -> Ast_compare.KBindings.add (Type_check.orig_kid kid) arg found)
        bindings Ast_compare.KBindings.empty
  | exception (Invalid_argument _ | Type_error.Type_error _) ->
      unsupported "a call of %s whose widths Sail does not instantiate" sail

(* The word type at a call of [sail] of a type of its signature whose width
   is a sum or product of width variables, each written as the caller's
   width that the call instantiates it at: [word (2 × 8)] for [bits(2 *
   'esize)] at ['esize] 8. A variable of the callee's change of variables
   is the width it stands for at the call. Other types need no resize. *)
and formal_at_call ?literal ~runtime ~bitvectors call sail callee formal =
  let env = env_of call in
  (* The caller's environment does not bind the callee's variables, which
     its synonyms may need. *)
  let expanded = try Type_check.Env.expand_synonyms env formal with Type_error.Type_error _ -> formal in
  match expanded with
  | Typ_aux (Typ_app (id, [A_aux (A_nexp n, _)]), _) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
      if List.exists (fun kid -> Ast_compare.KidSet.mem kid (tyvars_of_nexp n)) bitvectors then
        Some (Types.library "runtime bitvector")
      else if List.exists (fun kid -> Ast_compare.KidSet.mem kid (tyvars_of_nexp n)) runtime then None else
      (match Types.simplified (Types.expand n) with
       | Nexp_aux (Nexp_var kid, _) when not (match literal with Some (k, _) -> Ast_compare.Kid.compare k kid = 0 | None -> false) -> None
       | Nexp_aux (Nexp_constant constant, _) when Big_int.greater constant Big_int.zero ->
           (* A word of a width that only the call's context makes this one, as
              [bits(8 * 'size)] where the size is 4, is resized to it. *)
           Some (Types.word_type (Big_int.to_string constant))
       | Nexp_aux (Nexp_constant _, _) -> None
       | width ->
           let widths =
             Ast_compare.KBindings.fold (fun kid arg found ->
               match arg with A_aux (A_nexp at, _) -> Ast_compare.KBindings.add kid at found | _ -> found)
               (instantiation call sail) Ast_compare.KBindings.empty in
           let widths =
             match literal with
             | Some (kid, value) -> Ast_compare.KBindings.add kid (nconstant value) widths
             | None -> widths in
           let widths =
             List.fold_left (fun found (kid, stands_for) ->
               Ast_compare.KBindings.add kid (nexp_simp (subst_kids_nexp widths stands_for)) found)
               widths callee.changes in
           let variable kid =
             match Ast_compare.KBindings.find_opt kid widths with
             | Some at when empty_width at -> raise Empty_dimension
             | Some at -> Types.width_text at
             | None -> unsupported "a call of %s at a width that it does not fix" sail in
           (* A sum or product of widths is written as such at the call,
              [word (63 + 1)] for ['N + 1] at ['N] 63 and [word (8 × 8)]
              for [8 * 'N] at ['N] 8, and resized to and from the caller's
              number: [word 64] unifies with neither [word (α + 1)] nor
              [word (8 × α)]. *)
           Some (Types.library "word" ^ " (" ^ Types.formal_width ~variable width ^ ")"))
  | _ -> None

and model_call ctx exp f arguments =
  let sail = string_of_id f in
  consult sail;
  if Hashtbl.mem lem_diagnostic_externals sail then begin
    if List.exists (fun argument -> effectful argument || returns_early argument) arguments then
      unsupported "an effectful argument of %s" sail;
    if arguments <> [] then use "let";
    (* A numeral evaluated for nothing has the type of its own kind, which
       nothing else fixes. *)
    let evaluated argument =
      match value (operand ctx) argument with
      | G.Literal _ as numeral when is_integer (env_of argument) (typ_of argument) ->
          G.Ascription (numeral, match kind_of_typ (env_of argument) (typ_of argument) with
            | Natural -> "ℕ" | Integer -> Types.library "integer")
      | term -> term in
    List.fold_right (fun argument body -> G.Let (G.Wildcard, evaluated argument, body))
      arguments (G.Literal "()")
  end else if Hashtbl.mem unimplemented_externals sail then
    unsupported "the external or undefined function %s, which has no translated implementation" sail
  else
  match Hashtbl.find_opt callees sail with
  | Some callee ->
      (try
         if callee.recursive_widths <> [] then
           let instantiated = instantiation exp sail in
           let size_argument kid =
             match Ast_compare.KBindings.find_opt (Type_check.orig_kid kid) instantiated with
             | Some (A_aux (A_nexp width, _)) -> size ctx (env_of exp) width
             | _ -> unsupported "a call of %s without its recursive width %s" sail (string_of_kid kid) in
           let prefix = List.map size_argument callee.recursive_widths in
           call ctx exp sail callee ~prefix ~bitvectors:callee.recursive_widths arguments
         else if contains_dynamic_word exp || List.exists contains_dynamic_word arguments then
           dynamic_call ctx exp sail callee arguments
         else if contains_bounded_word exp || List.exists contains_bounded_word arguments then
           bounded_call ctx exp sail callee arguments
         else match split_unwritable ctx exp sail callee arguments with
         | Some term -> term
         | None -> call ctx exp sail callee arguments
       with Empty_dimension ->
         match inline_source ctx exp sail arguments with
         | Some term -> term
         | None -> unsupported "a call of %s that needs an empty dimension" sail)
  | None when (match arguments with a :: _ -> Type_check.Env.is_union_constructor f (env_of a) | [] -> false) ->
      (* A constructor of a union, applied to its payload unless that is
         [()]. *)
      require_constructor (env_of exp) f;
      let name = G.Name (constructor_name sail) in
      let constructed =
        if nullary_constructor (env_of exp) f then name else
        let payload =
          let env = env_of exp in
          match arguments, constructor_storage env (typ_of exp) f with
          | [argument], Some shape -> [shaped ctx shape argument]
          | _ -> List.map (value ctx) arguments in
        G.Apply (name, payload) in
      List.fold_left (fun inner group -> G.Apply (G.Name group, [inner]))
        constructed (Types.constructor_path sail)
  | None ->
      (match inline_source ctx exp sail arguments with
       | Some term -> term
       | None -> unsupported "a call of %s, which has not been translated" sail)

(* Recheck a small, binder-free pure source body at this exact call. This
   cannot capture caller variables or duplicate a computed argument. Nested
   source calls are translated normally, and active inlinings cannot recur.
   The ordinary definition remains preferred. *)
and inline_source ctx exp sail arguments =
  match Hashtbl.find_opt inline_bodies sail with
  | _ when Hashtbl.mem inline_active sail -> None
  | None -> None
  | Some (parameters, body) when List.length parameters = List.length arguments ->
      let rec simple (E_aux (aux, _) as argument) = match aux with
        | E_lit _ | E_sizeof _ -> true
        | E_app (id, [word]) when not (direct_call id)
            && List.mem (string_of_id id) ["__id"; "bitvector_length"] -> simple word
        | E_app (id, [E_aux (E_lit (L_aux (L_num _, _)), _);
                      E_aux (E_lit (L_aux (L_num _, _)), _)])
          when not (direct_call id) && List.mem (string_of_id id) ["sub_atom"; "mult_atom"] -> true
        | E_app (id, [word; high; low]) when not (direct_call id)
            && string_of_id id = "subrange_bits" -> full_word_slice word high low && simple word
        (* The checked unsigned word conversion is total and pure; treating
           it as simple permits safe duplication or reordering with the
           remaining single computed argument. Model-owned and unapproved
           same-named operations never satisfy this condition. *)
        | E_app (id, [word]) when List.mem (string_of_id id) ["UInt"; "UInt0"]
            && not (model_owned id)
            && Hashtbl.mem approved_externals (string_of_id id)
            && Library.name ("sail external " ^ string_of_id id) = "uint"
            && Library.name ("sail external signature " ^ string_of_id id) =
                 "forall ('n : Int). bitvector('n) -> {('m : Int), (0 <= 'm & 'm < 2 ^ 'n). int('m)}" -> simple word
        | E_id id ->
            (match local_entry ctx (string_of_id id) with
             | Some {term = (G.Name _ | G.Literal _); _} -> true
             | Some _ -> false
             | None -> not (is_register (env_of argument) id))
        | _ -> false in
      if List.exists (fun argument -> effectful argument || returns_early argument) arguments ||
         List.length (List.filter (fun argument -> not (simple argument)) arguments) > 1 then None
      else
      let checked = try
        let bindings = List.map2 (fun id argument -> string_of_id id, Type_check.strip_exp argument) parameters arguments in
        if List.length (List.sort_uniq String.compare (List.map fst bindings)) <> List.length bindings then raise Exit;
        let uses = Hashtbl.create 8 in
        let widths = Ast_compare.KBindings.fold (fun kid arg found -> match arg with
            | A_aux (A_nexp n, _) -> Ast_compare.KBindings.add kid n found
            (* Type arguments are recovered by rechecking after substitution;
               explicit type-variable syntax is rejected below. *)
            | A_aux (A_typ _, _) -> found
            | _ -> raise Exit) (instantiation exp sail) Ast_compare.KBindings.empty in
        (* Every callee type variable left in explicit syntax must be
           instantiated before rechecking in the caller's environment. *)
        let widths = ref widths in
        let covered variables = Ast_compare.KidSet.iter (fun kid ->
            match Ast_compare.KBindings.find_opt (Type_check.orig_kid kid) !widths with
            | Some value -> widths := Ast_compare.KBindings.add kid value !widths
            | None -> raise Exit) variables in
        let rec check_types (E_aux (aux, _)) = match aux with
          | E_id _ | E_lit _ -> ()
          | E_sizeof n -> covered (tyvars_of_nexp n)
          | E_constraint constraint_ -> covered (tyvars_of_constraint constraint_)
          | E_typ (typ, value) -> covered (tyvars_of_typ typ); check_types value
          | E_app (_, values) | E_tuple values -> List.iter check_types values
          | _ -> raise Exit in
        check_types body;
        let body = Spec_analysis.nexp_subst_exp !widths body |> Type_check.strip_exp in
        let rec substitute (E_aux (aux, annot) as whole) = match aux with
          | E_id id ->
              let name = string_of_id id in
              (match List.assoc_opt name bindings with
               | Some argument -> Hashtbl.replace uses name (1 + Option.value ~default:0 (Hashtbl.find_opt uses name)); argument
               | None -> raise Exit)
          | E_lit _ | E_sizeof _ | E_constraint _ -> whole
          | E_typ (typ, value) -> E_aux (E_typ (typ, substitute value), annot)
          | E_app (id, values) when not (List.mem_assoc (string_of_id id) bindings) &&
              not (Ast_compare.Bindings.mem id (Type_check.Env.get_locals (env_of exp))) ->
              E_aux (E_app (id, List.map substitute values), annot)
          | E_tuple values -> E_aux (E_tuple (List.map substitute values), annot)
          | _ -> raise Exit in
        let body = substitute body in
        List.iter2 (fun parameter argument ->
            if not (simple argument) && Option.value ~default:0 (Hashtbl.find_opt uses (string_of_id parameter)) <> 1 then raise Exit)
          parameters arguments;
        let expected = typ_of exp in
        let checked = Type_check.check_exp (env_of exp) body expected in
        (* The checker can return a more refined type than the call's.
           Keep the call's result carrier when constructing a concatenation
           directly: its intermediate shifts must already use that carrier. *)
        let rec use_call_carrier (E_aux (aux, (loc, annot)) as checked) =
          match aux with
          | E_app (id, _) when not (direct_call id) && string_of_id id = "bitvector_concat" ->
              E_aux (aux, (loc, Type_check.replace_typ expected annot))
          | E_typ (typ, inner) -> E_aux (E_typ (typ, use_call_carrier inner), (loc, annot))
          | _ -> checked in
        Some (use_call_carrier checked)
      with Exit | Type_error.Type_error _ | Failure _ | Invalid_argument _ -> None in
      Option.map (fun checked ->
          (* Rechecking copies the checked arguments. Reuse vector reads
             already evaluated by the caller when the copied access has
             identical source syntax. The inlining fragment has no binders. *)
          let reads = if ctx.entries = [] then [] else List.concat_map entries arguments in
          let reads = List.filter_map (fun (access, _) ->
            if List.exists (fun argument -> argument == access) reads
            then Some (Type_check.strip_exp access, access) else None) ctx.entries in
          let rec restore (E_aux (aux, annot) as expression) =
            match aux with
            | E_app (id, _) when string_of_id id = "plain_vector_access" ->
                Option.value ~default:expression (List.assoc_opt (Type_check.strip_exp expression) reads)
            | E_app (id, parts) -> E_aux (E_app (id, List.map restore parts), annot)
            | E_tuple parts -> E_aux (E_tuple (List.map restore parts), annot)
            | E_typ (typ, part) -> E_aux (E_typ (typ, restore part), annot)
            | _ -> expression in
          let checked = if reads = [] then checked else restore checked in
          Hashtbl.add inline_active sail ();
          Fun.protect ~finally:(fun () -> Hashtbl.remove inline_active sail) (fun () -> value ctx checked)) checked
  | Some _ -> None

(* A runtime width must determine one carrier for every signature word
   that mentions it. The specialized body must keep all digits above
   a word's effective width clear. It takes the effective widths before
   the ordinary arguments. A body invariant under the specialization
   reuses its ordinary definition. *)
and dynamic_call ctx exp sail callee arguments =
  let instantiated = instantiation exp sail in
  let selected = List.filter_map (fun kid ->
    match Ast_compare.KBindings.find_opt kid instantiated with
    | Some (A_aux (A_nexp at, _)) when Types.is_dynamic at -> Some (kid, at)
    | _ -> None) callee.width_parameters in
  let at_fixed_width actual formal =
    not (contains_dynamic_word actual) ||
    (is_dynamic actual &&
     match word_width (env_of exp) formal with
     | Some width ->
         Option.fold ~none:false ~some:(fun n -> Big_int.greater n Big_int.zero)
           (get_nexp_constant (Types.simplified (Types.expand width)))
     | None | (exception Type_error.Type_error _) -> false) in
  if selected = [] then begin
    if List.length arguments = List.length callee.formals &&
       List.for_all2 at_fixed_width arguments callee.formals &&
       at_fixed_width exp callee.formal_result then
      call ctx exp sail callee arguments
    else
      match inline_source ctx exp sail arguments with
      | Some term -> term
      | None -> unsupported "a call of %s without a signature index for its runtime bitvector" sail
  end else
  let kids = List.map fst selected in
  let names = List.map string_of_kid kids in
  let key = sail, Runtime_bitvector, names in
  consult (instance_key key);
  let name = match Hashtbl.find_opt instances key with
    | Some (Instance name) -> name
    | Some (Refused reason) -> unsupported "a runtime-bitvector call of %s, %s" sail reason
    | Some Invariant -> unsupported "a missing runtime-bitvector instance of %s" sail
    | None ->
        Hashtbl.replace instance_requests key ();
        instance_name Runtime_bitvector callee.graded_name callee.width_parameters names in
  let prefix = List.map (fun (_, at) -> size ctx (env_of exp) at) selected in
  try call ctx exp sail callee ~name ~prefix ~bitvectors:kids arguments with
  | Types.Unsupported _ as failure ->
      (* A different parameter can still determine a static result width
         through a change of variables, for example [esize - 1]. Split it
         at this call when Sail establishes a finite domain. The runtime
         bitvector arguments keep their representation in every branch. *)
      let widths = Ast_compare.KBindings.filter_map (fun _ (A_aux (arg, _)) ->
        match arg with A_nexp at -> Some at | _ -> None) instantiated in
      let restore = Types.save_imports () in
      let unwritable (_, derived) =
        let at = nexp_simp (subst_kids_nexp widths derived) in
        not (Types.is_dynamic at || Types.is_bounded at)
        && (match Types.width_text at with _ -> false | exception Types.Unsupported _ -> true) in
      let candidates = Fun.protect ~finally:restore (fun () ->
        List.fold_left (fun found change ->
          if unwritable change then Ast_compare.KidSet.union found (tyvars_of_nexp (snd change))
          else found) Ast_compare.KidSet.empty callee.changes) in
      (match Ast_compare.KidSet.elements candidates with
       | [kid] ->
           (match Ast_compare.KBindings.find_opt kid widths with
            | Some at when not (Types.is_dynamic at || Types.is_bounded at)
                           && Numeric_proof.prove __POS__ (env_of exp) (nc_gt at (nint 0)) ->
                (match literal_values exp at with
                 | Some values -> split_call ctx exp sail callee kid at values ~name ~prefix ~bitvectors:kids arguments
                 | None -> raise failure)
            | _ -> raise failure)
       | _ -> raise failure)

and bounded_call ctx exp sail callee arguments =
  let instantiated = instantiation exp sail in
  let env = env_of exp in
  let runtime = function
    | A_aux (A_nexp at, _) when Types.is_bounded at -> Some at
    | _ -> None in
  (* Sail may instantiate a width from a numeric argument while leaving
     an equal, separately named width in a vector element or tuple field.
     Use the width of the actual word, which determines how it is stored. *)
  let recover_width kid at =
    let rec widths (Typ_aux (formal, _)) (Typ_aux (actual, _)) =
      match formal, actual with
      | Typ_app (id, [A_aux (A_nexp n, _)]), Typ_app (word, [A_aux (A_nexp width, _)])
        when List.mem (string_of_id id) ["bits"; "bitvector"]
          && List.mem (string_of_id word) ["bits"; "bitvector"]
          && nexp_identical n (nvar kid) -> [width]
      | Typ_app (id, formals), Typ_app (same, actuals)
        when Ast_compare.Id.compare id same = 0 && List.length formals = List.length actuals ->
          List.concat (List.map2 (fun (A_aux (f, _)) (A_aux (a, _)) ->
            match f, a with A_typ f, A_typ a -> widths f a | _ -> []) formals actuals)
      | Typ_tuple formals, Typ_tuple actuals when List.length formals = List.length actuals ->
          List.concat (List.map2 widths formals actuals)
      | _ -> [] in
    let expand typ = Type_check.Env.expand_synonyms env typ in
    try
      let candidates = List.concat (List.map2 (fun formal actual -> widths (expand formal) (expand (typ_of actual)))
        (callee.formal_result :: callee.formals) (exp :: arguments)) in
      match List.find_opt Types.is_bounded candidates with
      | Some width when List.for_all (Types.same_carrier width) candidates
                        && Numeric_proof.prove __POS__ env (nc_eq width at) -> Some width
      | _ -> None
    with Invalid_argument _ | Type_error.Type_error _ | Types.Unsupported _ -> None in
  let effective_width kid = function
    | A_aux (A_nexp at, _) when Types.is_bounded at -> Some at
    | A_aux (A_nexp at, _) -> recover_width kid at
    | _ -> None in
  let bounded =
    List.filter_map (fun kid ->
      Option.bind (Ast_compare.KBindings.find_opt kid instantiated) (effective_width kid)
      |> Option.map (fun at -> kid, at)) callee.width_parameters in
  let split kid at reason =
    (* A small checked wrapper can compute directly in the caller's carrier
       even when its own signature cannot express the effective width. *)
    match inline_source ctx exp sail arguments with
    | Some term -> term
    | None ->
        (match literal_values exp at with
         | Some values -> split_call ctx exp sail callee kid at values arguments
         | None -> unsupported "a call of %s at a width bounded at run time, %s" sail reason) in
  let fixed_formal actual formal =
    not (contains_bounded_word actual)
    || (match word_width (env_of exp) formal with
        | Some width ->
            (match get_nexp_constant (Types.simplified (Types.expand width)) with
             | Some width -> Big_int.greater width Big_int.zero
             | None -> false)
        | None | (exception Type_error.Type_error _) -> false) in
  match bounded with
  | [] when List.length arguments = List.length callee.formals
            && List.for_all2 fixed_formal arguments callee.formals
            && fixed_formal exp callee.formal_result ->
      (* Sail checked the actual width against a constant that specializes
         the callee's signature. Resize from the caller's holding word to
         that width; no runtime specialization of the callee is needed. *)
      call ctx exp sail callee arguments
  | [] ->
      (* A change of variables can replace an original width parameter
         with a derived word width. Keep finite splitting for such a call. *)
      let original = Ast_compare.KBindings.fold (fun kid argument widths ->
        match runtime argument with Some at -> (kid, at) :: widths | None -> widths) instantiated [] in
      (match original with
       | [kid, at] -> split kid at ("whose signature has no word of width " ^ string_of_kid kid)
       | _ -> unsupported "a call of %s with a word of a width bounded at run time that its signature does not name" sail)
  | _ ->
      let selected = List.map (fun (kid, _) -> string_of_kid kid) bounded in
      let key = (sail, Holding, selected) in
      consult sail;
      consult (instance_key key);
      let bounded_instance name =
        call ctx exp sail callee ~name ~runtime:(List.map fst bounded)
          ~prefix:(List.map (fun (_, at) -> size ctx (env_of exp) at) bounded) arguments in
      (match Hashtbl.find_opt instances key with
       | Some Invariant -> call ctx exp sail callee arguments
       | Some (Instance name) -> bounded_instance name
       | Some (Refused reason) ->
           (match bounded with
            | [(kid, at)] -> split kid at reason
            | _ -> unsupported "a call of %s at several widths bounded at run time, %s" sail reason)
       | None ->
           let name = instance_name Holding callee.graded_name callee.width_parameters selected in
           Hashtbl.replace instance_requests key ();
           bounded_instance name)

(* A call at a width that no type names, of a callee whose signature has a
   word of a width derived from it, as the size of a memory access of
   [div('N, 8)] for [bits(8 * 'size)]: the call of the callee at each number
   that Sail proves the width may be ({!split_call}), when it does. *)
and split_unwritable ctx exp sail callee arguments =
  let refused = function Unsupported _ | Types.Unsupported _ | Type_error.Type_error _ -> true | _ -> false in
  if not (derived_formal (env_of exp) sail) then None
  else
    try
      Option.bind (unwritable_width exp sail) (fun (kid, at) ->
        Option.map (fun values -> split_call ctx exp sail callee kid at values arguments) (literal_values exp at))
    with e when refused e -> None

(* Whether a function's signature has a word whose width is neither a
   variable nor a number, as [bits(8 * 'size)]: its call at a width that no
   type names cannot pass or return that word as it is. *)
and derived_formal env sail =
  let rec derived typ =
    match (try Type_check.Env.expand_synonyms env typ with Type_error.Type_error _ -> typ) with
    | Typ_aux (Typ_app (id, [A_aux (A_nexp n, _)]), _) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
        (match Types.simplified (Types.expand n) with Nexp_aux ((Nexp_var _ | Nexp_constant _), _) -> false | _ -> true)
    | Typ_aux (Typ_app (id, arguments), _) when List.mem (string_of_id id) ["option"; "result"] ->
        List.exists (function A_aux (A_typ typ, _) -> derived typ | _ -> false) arguments
    | Typ_aux (Typ_tuple parts, _) -> List.exists derived parts
    | _ -> false in
  match Type_check.Env.get_val_spec (mk_id sail) env with
  | _, Typ_aux (Typ_fn (arguments, result), _) -> List.exists derived (result :: arguments)
  | _ -> false
  | exception _ -> false

(* The width of a callee that a call instantiates at a width that no type
   of the dimension class names, as [div('N, 8)] for the size of a memory
   access of ['N] digits, with the callee's variable. *)
and unwritable_width exp sail =
  (* A width names only the signature's variables, those a branch fixes to
     a number, and those held at run time; any other variable has no type
     to stand for it. *)
  let writable at =
    Ast_compare.KidSet.for_all (fun kid -> Types.names_width kid || Types.bounded_kid kid)
      (tyvars_of_nexp (Types.changed (Types.expand at)))
    && (match Types.width_text at with _ -> true | exception Types.Unsupported _ -> false) in
  Ast_compare.KBindings.fold (fun kid arg found ->
    match (found, arg) with
    | None, A_aux (A_nexp at, _) when get_nexp_constant (nexp_simp at) = None && not (Types.is_bounded at) ->
        if writable at then None else Some (kid, at)
    | _ -> found)
    (instantiation exp sail) None

(* The values that Sail proves a width bounded at run time may take at a
   call: those of a few to a few dozen numbers, from the least that it
   does not exclude up to the first power of two that it proves bounds
   it. *)
and literal_values exp at =
  let env = env_of exp in
  let proves constraint_ = try Numeric_proof.prove __POS__ env constraint_ with Type_error.Type_error _ -> false in
  let rec bound = function
    | [] -> None
    | k :: rest -> if proves (nc_lteq at (nint k)) then Some k else bound rest in
  match bound [1; 2; 4; 8; 16; 32; 64] with
  | Some top ->
      let values = List.filter (fun v -> not (proves (nc_neq at (nint v)))) (List.init (top + 1) Fun.id) in
      if values = [] then None else Some values
  | None -> None

(* An UNKNOWN word of a width bounded at run time: the choice that
   [unknown] makes, read for that many digits ([unknown_prefix]), in the word
   that holds it, with the digits from its width up clear. The request is
   the one [unknown] makes, and the word is the choice at that width,
   resized. *)
and bounded_unknown ctx exp =
  match word_width (env_of exp) (typ_of exp) with
  | None -> unsupported "an UNKNOWN word whose width is bounded at run time"
  | Some at ->
      let held = Types.typ (typ_of exp) in
      G.Ascription (library "unknown prefix" [size ctx (env_of exp) at], "machine " ^ (if String.contains held ' ' then "(" ^ held ^ ")" else held))

(* A call of a translated function at a width bounded at run time whose
   translation for a bounded width is refused: the call of its translation
   at each number the width may be: a conditional between two numbers,
   and otherwise a case on the width, the last number being every other.
   The words of the call are resized to their widths at that number. *)
and split_call ctx exp sail callee kid at values ?name ?(prefix = []) ?(bitvectors = []) arguments =
  if List.mem 0 values then unsupported "a call of %s at a width that may be empty" sail;
  let call_at value =
    call ctx exp sail callee ?name ~prefix ~bitvectors ~literal:(kid, Big_int.of_int value) arguments in
  let width = size ctx (env_of exp) at in
  match List.rev values with
  | [] -> unsupported "a call of %s at a width with no value" sail
  | [only] -> call_at only
  | [last; first] ->
      use "conditional";
      G.If (infix "natural equal" G.equal width (natural_literal (Big_int.of_int first)), call_at first, call_at last)
  | last :: reversed ->
      (* The case matches by the naturals' equality test, as a case by
         literals does ({!literal_case}). *)
      use "boolean";
      use "natural equal";
      use "natural numeral";
      let arms = List.map (fun value -> (G.Literal_pattern (string_of_int value), call_at value)) (List.rev reversed) in
      G.Case (width, arms @ [ (G.Wildcard, call_at last) ])

(* A call of a translated function, by [name], with the arguments
   [prefix] before those it keeps. *)
and call ctx exp sail callee ?(name = callee.graded_name) ?(prefix = []) ?(runtime = [])
    ?(bitvectors = []) ?literal arguments =
  (match Hashtbl.find_opt equality_requirements sail with
   | None -> ()
   | Some parameters ->
       let actuals = instantiation exp sail in
       List.iter (fun kid ->
         match Ast_compare.KBindings.find_opt (Type_check.orig_kid kid) actuals with
         | Some (A_aux (A_typ typ, _)) -> Types.require_equality typ
         | _ -> unsupported "a call of %s without its equality parameter %s" sail (string_of_kid kid))
         parameters);
  if Hashtbl.mem retained_library_functions sail then begin
    let safe_argument (E_aux (aux, _) as argument) = match aux with
      | E_lit _ | E_sizeof _ -> true
      | E_id id -> not (is_register (env_of argument) id)
      | _ -> false in
    let dropped i argument =
      (callee.formals = [] && List.length arguments = 1 && is_unit_typ (typ_of argument)) ||
      not (Option.value ~default:true (List.nth_opt callee.kept i)) in
    if List.exists Fun.id (List.mapi (fun i argument -> dropped i argument && not (safe_argument argument)) arguments) then
      unsupported "a call of %s with an unevaluated omitted argument" sail
  end;
  (* A literal unit parameter is omitted from the emitted signature, while
     named unit parameters remain ordinary parameters, including in tuples. *)
  let arguments =
    match callee.formals, arguments with
    | [], [a] when is_unit_typ (typ_of a) -> []
    | _ -> arguments in
  let kept = List.filteri (fun i _ -> Option.value ~default:true (List.nth_opt callee.kept i)) arguments in
  let keep list default = List.filteri (fun i _ -> Option.value ~default:true (List.nth_opt callee.kept i))
      (List.mapi (fun i _ -> Option.value ~default (List.nth_opt list i)) arguments) in
  let generic = keep callee.generic false and kinds = keep callee.kinds None in
  let formals = keep (List.map Option.some callee.formals) None in
  let at_call = formal_at_call ?literal ~runtime ~bitvectors exp sail callee in
  let bitvector_type text = Library.has "runtime bitvector" && text = Library.name "runtime bitvector" in
  let env = env_of exp in
  let indexed = List.mapi (fun index formal -> index, formal) formals in
  let independent index width =
    let mentions typ = Ast_compare.KidSet.mem width (tyvars_of_typ typ) in
    not (mentions callee.formal_result) &&
    not (List.exists (fun (position, formal) -> position <> index &&
      Option.fold ~none:false ~some:(fun typ -> not (is_integer env typ) && mentions typ) formal) indexed) in
  let positions = List.filter_map (fun (index, formal) ->
    match Option.bind formal (word_width env) with
    | Some (Nexp_aux (Nexp_var width, _)) when independent index width -> Some (List.length prefix + index)
    | _ | (exception Type_error.Type_error _) -> None) indexed in
  if positions <> [] then Hashtbl.replace independent_word_inputs name positions;
  (* A word whose width in the signature is a sum or product of width
     variables, written otherwise at the call, is resized to it. *)
  let pass ((generic, kind), formal) a =
    match Option.bind formal at_call with
    | Some wanted when bitvector_type wanted && is_bounded a ->
        library "make runtime bitvector" [digits ctx a; unsigned_word ctx a]
    | Some wanted when bitvector_type wanted && not (is_dynamic a) ->
        library "runtime bitvector of word" [ascribe a (value ctx a)]
    | Some wanted when not (bitvector_type wanted) && is_dynamic a ->
        G.Ascription (library "word of runtime bitvector" [value ctx a], wanted)
    | Some wanted when wanted <> Types.typ (typ_of a) ->
        G.Ascription (library "resize" [ascribe a (value ctx a)], wanted)
    | None when is_dynamic a ->
        unsupported "a call of %s with no carrier for its runtime bitvector argument" sail
    | _ ->
        (match Option.bind formal (product_storage (env_of exp)) with
         | Some shape -> shaped ctx shape a
         | None -> argument ctx ~generic ~kind a) in
  let call =
    match prefix @ List.map2 pass (List.combine (List.combine generic kinds) formals) kept with
    | [] -> G.Name name
    | all -> G.Apply (G.Name name, all) in
  let call = if partial_function sail then library "partial call" [call] else call in
  let shown ~atomic typ =
    if is_integer env typ then (match kind_of_typ env typ with Natural -> "ℕ" | Integer -> Types.library "integer")
    else Types.typ ~atomic typ in
  let machine text = "machine " ^ (if String.contains text ' ' then "(" ^ text ^ ")" else text) in
  (* The arguments fix the widths of the result unless one of its
     variables is the width of no word among them. *)
  let fixed_by_arguments =
    Ast_compare.KidSet.subset (tyvars_of_typ callee.formal_result)
      (List.fold_left (fun found typ -> Ast_compare.KidSet.union found (tyvars_of_typ typ))
         Ast_compare.KidSet.empty (List.filter_map Fun.id formals)) in
  (* The call has the carrier types written by the callee. Convert nested
     words to the caller's types, preserving all constructors and effects. *)
  let expand typ = try Type_check.Env.expand_synonyms env typ with Type_error.Type_error _ -> typ in
  let unchanged typ = (fun ~atomic -> shown ~atomic typ), None in
  let convert resize term = Option.fold ~none:term ~some:(fun resize -> resize term) resize in
  let compound text ~atomic = if atomic then "(" ^ text ^ ")" else text in
  let product actuals parts ~atomic =
    let component actual (source, _) =
      let atomic = match expand actual with Typ_aux (Typ_tuple _, _) -> true | _ -> false in
      source ~atomic in
    compound (String.concat " × " (List.map2 component actuals parts)) ~atomic in
  let rec resize_result formal actual =
    match at_call formal with
    | Some wanted when bitvector_type wanted && wanted <> Types.typ actual ->
        compound wanted, Some (fun term ->
          G.Ascription (library "word of runtime bitvector" [term], Types.typ actual))
    | Some wanted when not (bitvector_type wanted) && bitvector_type (Types.typ actual) ->
        compound wanted, Some (fun term ->
          library "runtime bitvector of word" [G.Ascription (term, wanted)])
    | Some wanted when wanted <> Types.typ actual ->
        compound wanted, Some (fun term -> G.Ascription (library "resize" [term], Types.typ actual))
    | _ ->
        match expand formal, expand actual with
        | Typ_aux (Typ_tuple formals, _), Typ_aux (Typ_tuple actuals, _)
          when List.length formals = List.length actuals ->
            let parts = List.map2 resize_result formals actuals in
            if List.for_all (fun (_, resize) -> resize = None) parts then unchanged actual else
            let binders, contents = tuple_resize parts in
            product actuals parts, Some (fun term -> G.Let (binders, term, contents))
        | Typ_aux (Typ_app (f, [A_aux (A_typ f_ok, _); A_aux (A_typ f_err, _)]), _),
          Typ_aux (Typ_app (a, [A_aux (A_typ a_ok, _); A_aux (A_typ a_err, _)]), _)
          when string_of_id f = "result" && string_of_id a = "result" ->
            let ok, resize_ok = resize_result f_ok a_ok and err, resize_err = resize_result f_err a_err in
            if resize_ok = None && resize_err = None then unchanged actual else
            let source ~atomic =
              compound (Types.library "sail type result" ^ " " ^ ok ~atomic:true ^ " " ^ err ~atomic:true) ~atomic in
            let arm ctor variable resize =
              let ctor = constructor_name ctor in
              let variable = mark variable in
              G.Constructor_pattern (ctor, [G.Variable variable]),
              G.Apply (G.Name ctor, [convert resize (G.Name variable)]) in
            source,
            Some (fun term -> G.Case (term, [arm "Ok" "success" resize_ok; arm "Err" "error" resize_err]))
        | Typ_aux (Typ_app (f, [A_aux (A_typ formal, _)]), _),
          Typ_aux (Typ_app (a, [A_aux (A_typ payload, _)]), _)
          when string_of_id f = "option" && string_of_id a = "option" ->
            let source, resize = resize_result formal payload in
            if resize = None then unchanged actual else
            let option ~atomic =
              compound (Types.library "sail type option" ^ " " ^ source ~atomic:true) ~atomic in
            let some = constructor_name "Some" and none = constructor_name "None" in
            let x = mark "result_value" in
            option, Some (fun term ->
              G.Case (term, [
                G.Constructor_pattern (some, [G.Variable x]), G.Apply (G.Name some, [convert resize (G.Name x)]);
                G.Constructor_pattern (none, []), G.Name none]))
        | _ -> unchanged actual
  and tuple_resize parts =
    let variables = List.mapi (fun i _ -> mark ("result_" ^ string_of_int (i + 1))) parts in
    let contents = List.map2 (fun x (_, resize) -> convert resize (G.Name x)) variables parts in
    G.Tuple_pattern (List.map (fun x -> G.Variable x) variables), G.Tuple contents in
  let typed text =
    if fixed_by_arguments then call
    else G.Ascription (call, if callee.effectful then machine text else text) in
  let actual = typ_of exp in
  let ordinary () =
    if not callee.open_result then call else
    let result = Types.typ actual in
    G.Ascription (call, if callee.effectful then machine result else result) in
  match expand callee.formal_result, expand actual with
    | Typ_aux (Typ_tuple formals, _), Typ_aux (Typ_tuple actuals, _) when List.length formals = List.length actuals ->
      let parts = List.map2 resize_result formals actuals in
      if List.for_all (fun (_, resize) -> resize = None) parts then ordinary ()
      else
        let pattern, contents = tuple_resize parts in
        let typed = typed (product actuals parts ~atomic:false) in
        if callee.effectful then G.Bind (pattern, typed, pure contents)
        else G.Let (pattern, typed, contents)
    | _ ->
        match resize_result callee.formal_result actual with
        | _, None -> ordinary ()
        | source, Some resize ->
            let typed = typed (source ~atomic:false) in
            if callee.effectful then
              let x = mark (if word_width env actual <> None then "result_word" else "call_result") in
              G.Bind (G.Variable x, typed, pure (resize (G.Name x)))
            else
              match resize typed with
              | G.Ascription (result, _) when fixed_by_arguments && word_width env actual <> None -> result
              | result -> result

(* A word that is resized at once, so that its own resize, if any, is
   left out. *)
and unresized ctx exp =
  match exp with
  | E_aux (E_app (f, [l; r]), _) when not (direct_call f) && string_of_id f = "bitvector_concat" ->
      (match concatenation ctx (env_of exp) (typ_of exp) l r with G.Apply (G.Library "resize", [inner]) -> inner | t -> t)
  | E_aux (E_typ (_, inner), _) -> unresized ctx inner
  | _ -> value ctx exp

(* An argument: an integer at the kind Sail's type gives it, and a word
   at the width Sail's type gives it when nothing else fixes it. *)
and argument ctx ~generic ~kind exp =
  if is_integer (env_of exp) (typ_of exp) then
    let number = numeric ctx exp in
    match kind with
    | Some wanted when wanted <> snd number -> coerce wanted number
    | _ -> fst number
  else if generic then ascribe exp (value ctx exp)
  else value ctx exp

(* A concatenation. Its Graded type is a word whose width type is the sum
   of the parts' width types, so at a fixed Sail width it is resized to
   that width, which changes no digit. *)
and concatenation ctx env typ left right =
  let rec parts exp =
    match exp with
    | E_aux (E_app (f, [l; r]), _) when not (direct_call f) && string_of_id f = "bitvector_concat" -> parts l @ parts r
    | E_aux (E_typ (_, inner), _) -> parts inner
    | other -> [other] in
  let parts = List.filter (fun part -> not (empty_concatenation_operand ~is_empty:empty_width part))
      (parts left @ parts right) in
  match parts with
  | [] -> unsupported "a concatenation with an empty result"
  | [part] ->
      let term = value ctx part in
      if Types.typ (typ_of part) = Types.typ typ then term else library "resize" [ascribe part term]
  | parts ->
      use "concatenate";
      let pieces = List.map (fun part -> ascribe part (value ctx part)) parts in
      let rec chain = function
        | [] -> assert false
        | [last] -> last
        | first :: rest -> G.Infix (G.concatenation, first, chain rest) in
      (* The width type of the chain: the sum of its parts', nested to the
         right; [None] where a part's is not a sum or product of widths. *)
      let chained () =
        let width part =
          if Types.is_bit (typ_of part) then "1"
          else match word_width (env_of part) (typ_of part) with
            | Some n -> Types.width_text n
            | None -> raise (Types.Unsupported (string_of_typ (typ_of part))) in
        let operand text = if String.contains text ' ' then "(" ^ text ^ ")" else text in
        let rec sum = function
          | [] -> assert false
          | [last] -> width last
          | first :: rest -> operand (width first) ^ " " ^ Library.name "width sum" ^ " " ^ operand (sum rest) in
        try Some (sum parts) with Types.Unsupported _ -> None in
      match word_width env typ with
      | Some width when get_nexp_constant (nexp_simp width) <> None -> library "resize" [chain pieces]
      | Some width when (try Some (Types.width_text width) with Types.Unsupported _ -> None) <> chained () ->
          library "resize" [chain pieces]
      | _ -> chain pieces

(* A value that the function returns, made of the shape of its result. *)
and result ctx exp =
  match ctx.returns with
  | None -> value ctx exp
  | Some (Word_carrier carrier) ->
      let term = value ctx exp in
      if ambiguous term || carrier = Types.typ (typ_of exp) then term
      else resize_to carrier term
  | Some shape -> shaped ctx shape exp

(* A pure expression as a value of [wanted], its type where it is used: a
   number of the kind of [wanted], as the declared type of a constant gives
   its uses. *)
and value_at ctx wanted exp =
  let env = env_of exp in
  if is_integer env wanted && is_integer env (typ_of exp) then coerce (kind_of_typ env wanted) (numeric ctx exp)
  else conform wanted exp (value ctx exp)

and shaped ctx shape exp =
  let (E_aux (aux, _)) = exp in
  match (shape, aux) with
  | _, (E_typ (_, inner) | E_internal_return inner | E_block [inner]) -> shaped ctx shape inner
  | _, (E_let (bound, rhs, body) | E_internal_plet (bound, rhs, body)) when not (effectful rhs) ->
      binding ctx bound rhs body (fun ctx exp -> shaped ctx shape exp)
  | _, E_match (scrutinee, arms) ->
      let arms = List.map (arm ~scrutinee ctx (fun ctx body -> shaped ctx shape body))
        (trim_exhaustive_constructor_default scrutinee arms) in
      let subject = match_value ctx scrutinee in
      (match shape with
       | Number kind ->
           (match enumeration_index scrutinee subject arms with
            | Some index -> coerce kind (index, Natural)
            | None -> G.Case (subject, arms))
       | _ -> G.Case (subject, arms))
  | Number kind, _ when is_integer (env_of exp) (typ_of exp) -> coerce kind (numeric ctx exp)
  | Word_carrier carrier, _ ->
      let term = value ctx exp in
      if carrier = Types.typ (typ_of exp) then term else resize_to carrier (ascribe exp term)
  | Components shapes, E_tuple parts when List.length shapes = List.length parts ->
      G.Tuple (List.map2 (fun shape part -> match shape with Some shape -> shaped ctx shape part | None -> value ctx part) shapes parts)
  | Components _, E_if (condition, yes, no) ->
      let branches = { ctx with renames = branch_names yes no @ ctx.renames } in
      G.If (value ctx condition, shaped branches shape yes, shaped branches shape no)
  | _ -> value ctx exp

(* Computations. *)

(* The entries of vectors that a statement's own values read, innermost
   first, outside its conditional parts and the scopes of its bindings: a
   computation reads each before the statement, as Sail's rewrites bind
   the results of the calls it makes. *)
and entries exp =
  let rec within (E_aux (aux, _) as e) =
    match aux with
    | E_app (f, [v; i]) when not (direct_call f) && string_of_id f = "plain_vector_access" -> within v @ within i @ [e]
    | E_app (f, _) when not (direct_call f) && List.mem (string_of_id f) ["and_bool"; "or_bool"; "foreach#"; "while#"; "until#"] -> []
    | E_app (_, arguments) | E_tuple arguments | E_vector arguments | E_list arguments -> List.concat_map within arguments
    | E_typ (_, inner) | E_field (inner, _) | E_internal_return inner -> within inner
    | E_if (condition, _, _) | E_match (condition, _) -> within condition
    | E_let (_, rhs, _) -> within rhs
    | E_cons (a, b) | E_vector_append (a, b) -> within a @ within b
    | E_struct (_, fields) -> List.concat_map (fun (FE_aux (FE_fexp (_, e), _)) -> within e) fields
    | E_struct_update (record, fields) -> within record @ List.concat_map (fun (FE_aux (FE_fexp (_, e), _)) -> within e) fields
    | _ -> [] in
  let (E_aux (aux, _)) = exp in
  if not (effectful exp) then within exp
  else
    match aux with
    | E_typ (_, inner) -> entries inner
    | E_internal_return inner | E_throw inner | E_assign (_, inner) -> within inner
    | E_let (_, rhs, _) | E_internal_plet (_, rhs, _) -> if effectful rhs then [] else within rhs
    | E_if (condition, _, _) | E_assert (condition, _) | E_match (condition, _) -> within condition
    | E_app (f, _) when not (direct_call f) && List.mem (string_of_id f) ["and_bool"; "or_bool"; "foreach#"] -> []
    | E_app (_, arguments) -> List.concat_map within arguments
    | _ -> []

and reads_entries (E_aux (aux, _)) =
  let any = List.exists reads_entries in
  match aux with
  | E_app (f, arguments) -> (not (direct_call f) && string_of_id f = "plain_vector_access") || any arguments
  | E_typ (_, e) | E_field (e, _) | E_internal_return e | E_throw e | E_assign (_, e) | E_exit e | E_return e -> reads_entries e
  | E_block es | E_tuple es | E_vector es | E_list es -> any es
  | E_if (a, b, c) -> any [a; b; c]
  | E_cons (a, b) | E_vector_append (a, b) | E_let (_, a, b) | E_internal_plet (_, a, b) | E_var (_, a, b) -> any [a; b]
  | E_struct (_, fields) -> any (List.map (fun (FE_aux (FE_fexp (_, e), _)) -> e) fields)
  | E_struct_update (e, fields) -> any (e :: List.map (fun (FE_aux (FE_fexp (_, e), _)) -> e) fields)
  | E_match (e, arms) ->
      reads_entries e || List.exists (fun (Pat_aux (a, _)) -> match a with Pat_exp (_, e) -> reads_entries e | Pat_when (_, g, e) -> any [g; e]) arms
  | _ -> false

and translation = { Control_flow.numeric; value; computation; effectful }

and computation ctx exp : G.term = with_entries ctx ~collect:entries [exp] (fun ctx -> statement ctx exp)

(* A branch may return narrower words than the surrounding computation.
   Convert its result after its effects, including any word in a tuple. *)
and computation_at ctx wanted exp =
  if ctx.early then computation ctx exp else
  let name = mark "branch_result" in
  let value = G.Name name in
  let adjusted = conform wanted exp value in
  if adjusted = value then computation ctx exp
  else G.Bind (G.Variable name, computation (operand ctx) exp, pure adjusted)

(* The entries of vectors that a test which only reads registers reads,
   its operands' included: Sail's types keep each index in range, so an
   entry may be read before a conjunction or disjunction tests it. *)
and test_entries (E_aux (aux, _) as exp) =
  match aux with
  | E_app (f, arguments) when not (direct_call f) && List.mem (string_of_id f) ["and_bool"; "or_bool"; "not_bool"] -> List.concat_map test_entries arguments
  | E_internal_plet (_, rhs, body) -> entries rhs @ test_entries body
  | E_typ (_, inner) | E_internal_return inner -> test_entries inner
  | _ -> entries exp

(* The entries of vectors that expressions read, as [collect] finds
   them, each read into a variable before [continue]. *)
and with_entries ctx ~collect exps continue =
  (* A pure body returns early by values, including in-range vector reads. *)
  if ctx.early then continue ctx
  else
  match List.filter (fun access -> not (List.exists (fun (e, _) -> e == access) ctx.entries)) (List.concat_map collect exps) with
  | [] -> continue ctx
  | accesses ->
      let ctx, binds =
        List.fold_left (fun (ctx, binds) access ->
          match access with
          | E_aux (E_app (_, [v; i]), _) ->
              let vector = value ctx v and index = natural ctx i in
              let base = match vector with G.Name x -> unmarked x | _ -> "entry" in
              let name =
                fresh ctx ~uses:exps
                  (match index with
                   | G.Name i -> base ^ "_" ^ unmarked i
                   | G.Literal k when int_of_string_opt k <> None -> base ^ "_" ^ k
                   | _ -> base ^ "_entry") in
              if List.exists (fun (n, _) -> n = name) binds then
                unsupported "two entries of %s read by one statement" base;
              ({ ctx with entries = (access, G.Name name) :: ctx.entries }, (name, library "vector_access" [vector; index]) :: binds)
          | _ -> (ctx, binds)) (ctx, []) accesses in
      List.fold_left (fun body (name, read) -> G.Bind (G.Variable name, read, body)) (continue ctx) binds

and statement ctx exp : G.term =
  let (E_aux (aux, _)) = exp in
  let env = env_of exp in
  (* A value whose parts read entries of vectors is a computation. *)
  let structured = match aux with E_let _ | E_internal_plet _ | E_if _ | E_typ _ | E_match _ -> true | _ -> false in
  if not (stateful ctx exp) && not (structured && reads_entries exp) then
    match aux with E_internal_return inner -> continued ctx (result ctx inner) | _ -> continued ctx (result ctx exp)
  else
    match aux with
    | E_typ (_, inner) -> computation ctx inner
    | E_internal_return inner -> computation ctx inner
    (* A pure body returns early with the left injection of its sum, and
       chooses between its branches by a value. *)
    | E_app (f, [returned]) when ctx.early && not (direct_call f) && string_of_id f = "early_return" ->
        library "early return" [result { ctx with returns = ctx.returned } returned]
    (* A computation returns early by the abrupt ending of its body. *)
    | E_app (f, [returned]) when ctx.escaping && not (direct_call f) && string_of_id f = "early_return" ->
        library "return_early" [result { ctx with returns = ctx.returned } returned]
    | E_if (condition, yes, no) when decided condition <> None ->
        computation_at ctx (typ_of exp) (if decided condition = Some true then yes else no)
    (* Tests of a variable against literals choose an arm by a case, which
       reads no register and so needs nothing named before it. *)
    | E_if _ when (match literal_chain exp with
        | Some (_, _, _, last) -> not (is_unit_return last)
        | None -> false) ->
        let scrutinee, arms, last, ctx = literal_case ctx (Option.get (literal_chain exp)) in
        let at_result ctx = computation_at ctx (typ_of exp) in
        G.Case (scrutinee, List.map (fun (pattern, branches, yes) -> (pattern, at_result branches yes)) arms
                           @ [ (G.Wildcard, at_result ctx last) ])
    | E_if (condition, yes, no) when ctx.early ->
        let named = { ctx with renames = branch_names yes no @ ctx.renames } in
        G.If (value ctx condition, computation named yes, computation named no)
    | E_let (bound, rhs, body) when stateful ctx rhs -> monadic_binding ctx bound rhs body
    | E_let (bound, rhs, body) -> binding ctx bound rhs body computation
    (* An assertion of [true], as the rewrites put at the start of a
       measured loop's body to give it an effect, does nothing. *)
    | E_internal_plet (bound, rhs, body) when is_unit_pattern bound && asserts_true rhs -> computation ctx body
    (* An assertion that the branch being translated fails, as one of
       the constraints on the widths of a function for the values of the
       widths that the branch fixes, fails the computation, and nothing runs
       after it. An assertion of [false] is written as the source has it. *)
    | E_internal_plet (bound, rhs, body) when is_unit_pattern bound ->
        (match falsified rhs with
         | Some literal ->
             let failure = library "fail" [G.Literal "()"] in
             if literal then G.Sequence (computation ctx rhs, failure) else failure
         | None -> monadic_binding ctx bound rhs body)
    | E_assert (condition, _) when decided condition = Some false && not (is_false condition) -> library "fail" [G.Literal "()"]
    | E_internal_plet (bound, rhs, body) -> monadic_binding ctx bound rhs body
    | E_if (condition, yes, no) when is_unit_return no ->
        guard (testing ctx condition [yes]) (test_of condition) (fun ctx -> computation ctx yes)
    | E_if (condition, yes, no) ->
        let named ctx = { ctx with renames = branch_names yes no @ ctx.renames } in
        branch (testing ctx condition [yes; no]) (test_of condition)
          (fun ctx -> computation_at (named ctx) (typ_of exp) yes)
          (fun ctx -> computation_at (named ctx) (typ_of exp) no)
    | E_app (f, _) when not (direct_call f) && List.mem (string_of_id f) ["and_bool"; "or_bool"] -> boolean (testing ctx exp []) (test_of exp)
    | E_app (f, arguments) -> effectful_call ctx exp f arguments
    | E_tuple parts when List.exists effectful parts ->
        let (E_aux (_, annot)) = exp in
        evaluate_operands ctx parts (fun ctx parts ->
          continued ctx (result ctx (E_aux (E_tuple parts, annot))))
    | E_assign (LE_aux (LE_id reg, _), new_value) when is_register env reg ->
        let stored_type = Type_check.Env.get_register reg env in
        library "write_register" [G.Name (register_lens reg); register_contents ctx env stored_type new_value]
    | E_assign (LE_aux (LE_deref reference, _), new_value) ->
        (match register_payload reference with
         | Some stored_type when not (effectful reference || returns_early reference) ->
             library "write_register" [value ctx reference; register_contents ctx env stored_type new_value]
         | _ -> unsupported "a register reference write without a pure lens")
    | E_id reg when is_register env reg -> library "read_register" [G.Name (register_lens reg)]
    | E_throw error -> library "throw" [value ctx error]
    (* Sail evaluates the unit argument before stopping the model. *)
    | E_exit argument ->
        if returns_early argument then unsupported "an early return in an exit argument";
        let failure = library "fail" [G.Literal "()"] in
        if effectful argument then
          let inner = { (operand ctx) with early = false; escaping = false } in
          G.Sequence (G.Ascription (computation inner argument, "machine unit"), failure)
        else failure
    | E_assert (condition, _) -> assertion (testing ctx condition []) (test_of condition)
    | E_match (scrutinee, arms) when effectful scrutinee ->
        let arms = trim_exhaustive_constructor_default scrutinee arms in
        let uses = List.concat_map (fun (Pat_aux (arm, _)) ->
          match arm with Pat_exp (_, body) -> [body] | Pat_when (_, guard, body) -> [guard; body]) arms in
        bind_operand ctx ~uses scrutinee (fun ctx scrutinee ->
          G.Case (match_value ctx scrutinee, List.map (arm ~scrutinee ctx (fun ctx -> computation_at ctx (typ_of exp))) arms))
    | E_match (scrutinee, arms) ->
        let at_result ctx = computation_at ctx (typ_of exp) in
        G.Case (match_value ctx scrutinee, List.map (arm ~scrutinee ctx at_result) (trim_exhaustive_constructor_default scrutinee arms))
    | E_try (body, arms) ->
        (* The function boundary lifts handlers that contain early returns
           to [handle_exceptions], where a return bypasses the handler. *)
        if not ctx.escaping && returns_early exp then unsupported "an early return inside an exception handler";
        let bodies = List.map (fun (Pat_aux (arm, _)) ->
          match arm with Pat_exp (_, body) -> body | Pat_when (_, _, body) -> body) arms in
        let exception_name = fresh ctx ~uses:bodies "caught" in
        let arms = trim_shadowed_enum_arms arms in
        let translated = List.map (arm ctx computation) arms in
        let catches_all = match List.rev translated with
          | (G.Variable _, _) :: _ | (G.Wildcard, _) :: _ -> true
          | _ ->
              match arms with
              | Pat_aux ((Pat_exp ((P_aux (_, annot) as pattern), _)
                         | Pat_when ((P_aux (_, annot) as pattern), _, _)), _) :: _ ->
                  constructor_arms_exhaustive (Type_check.env_of_annot annot)
                    (Type_check.typ_of_pat pattern) arms
              | [] -> false in
        let translated = if catches_all then translated else translated @ [G.Wildcard, library "throw" [G.Name exception_name]] in
        library "handle" [computation ctx body; G.Lambda ([G.Variable exception_name], G.Case (G.Name exception_name, translated))]
    | _ -> unsupported "the computation %s" (string_of_exp exp)

and returns_variable name exp =
  let rec strip (E_aux (aux, _) as e) = match aux with E_typ (_, inner) -> strip inner | _ -> e in
  match strip exp with
  | E_aux (E_internal_return returned, _) -> (match strip returned with E_aux (E_id x, _) -> string_of_id x = name | _ -> false)
  | _ -> false

and asserts_true (E_aux (aux, _)) =
  let is_true (E_aux (aux, _)) = match aux with E_lit (L_aux (L_true, _)) -> true | _ -> false in
  match aux with
  | E_assert (condition, _) -> is_true condition
  | E_app (f, condition :: _) when not (direct_call f) && string_of_id f = "assert" -> is_true condition
  | E_typ (_, inner) -> asserts_true inner
  | _ -> false

and is_false (E_aux (aux, _)) =
  match aux with
  | E_lit (L_aux (L_false, _)) -> true
  | E_typ (_, inner) -> is_false inner
  | _ -> false

(* Whether an expression is an assertion that the branch being translated
   falsifies: [Some true] for the literal [false] and [Some false] for a
   condition that the values of the branch decide. *)
and falsified exp =
  let rec condition (E_aux (aux, _)) =
    match aux with
    | E_assert (condition, _) -> Some condition
    | E_app (f, condition :: _) when not (direct_call f) && string_of_id f = "assert" -> Some condition
    | E_typ (_, inner) -> condition inner
    | _ -> None in
  match condition exp with
  | Some c when decided c = Some false -> Some (is_false c)
  | _ -> None

and is_unit_return (E_aux (aux, _)) =
  match aux with
  | E_lit (L_aux (L_unit, _)) -> true
  | E_internal_return inner | E_typ (_, inner) -> is_unit_return inner
  | _ -> false

and register_contents ctx env stored_type new_value =
  if is_integer env stored_type then
    (* Registers use their emitted type, including integers whose source
       types carry a nonnegative range. *)
    coerce (stored_number_kind stored_type) (numeric ctx new_value)
  else
    let term = value ctx new_value in
    match word_width env stored_type, word_width env (typ_of new_value) with
    | Some stored, Some actual when not (Types.same_carrier stored actual) ->
        (* Sail equality of widths does not alter the Graded carrier. *)
        library "resize" [ascribe new_value term]
    | _ -> term

(* Preserve the type of a numeric choice whose result is shadowed or
   discarded: the choice remains observable, but no use fixes its type. *)
and typed_discarded_choice pattern rhs body value =
  match pattern, value with
  | G.Variable name, G.Library "unknown"
    when is_integer (env_of rhs) (typ_of rhs) &&
         (Simplify.occurrences name body = 0 ||
          Simplify.occurrences name (Simplify.simplify body) = 0) ->
      let number = match kind_of_typ (env_of rhs) (typ_of rhs) with
        | Natural -> "ℕ"
        | Integer -> Types.library "integer" in
      G.Ascription (value, "machine " ^ number)
  | _ -> value

and monadic_binding ctx bound rhs body =
  if is_unit_pattern bound && ctx.early then
    match computation (operand ctx) rhs with
    | G.Apply (G.Library "early return", [_]) as returned -> returned
    | value -> G.Bind (G.Wildcard, value, computation (forget ctx) body)
  else if is_unit_pattern bound then G.Sequence (computation (operand ctx) rhs, computation (forget ctx) body)
  else
    match bound_id bound with
    | _ when not (stateful ctx rhs) -> binding ctx bound rhs body computation
    (* A computation whose value is returned at once is the result itself,
       made of the kind of the function's result. *)
    | Some id when returns_variable (string_of_id id) body -> computation ctx rhs
    | Some id when (not ctx.early) && is_temporary (string_of_id id) && Option.is_some (condition_use id body) ->
        let statement, rest = Option.get (condition_use id body) in
        let test = test_of rhs in
        let rec untyped = function E_aux (E_typ (_, inner), _) -> untyped inner | other -> other in
        let first =
          match untyped statement with
          | E_aux (E_if (_, yes, no), _) when is_unit_return no ->
              guard (testing ctx rhs [yes]) test (fun ctx -> computation ctx yes)
          | E_aux (E_if (_, yes, no), _) ->
              branch (testing ctx rhs [yes; no]) test (fun ctx -> computation ctx yes) (fun ctx -> computation ctx no)
          | _ -> assertion (testing ctx rhs []) test in
        (match rest with None -> first | Some rest -> G.Sequence (first, computation (forget ctx) rest))
    | Some id when is_temporary (string_of_id id) -> temporary ctx bound id rhs body
    | _ ->
        (* A tuple of temporaries is named after the variables its
           components are given to, as for a pure [let]. *)
        let storage = expression_storage ctx rhs in
        let p, inner = pattern ?storage { ctx with renames = tuple_names ctx bound body @ ctx.renames } bound in
        (* The value is made of the kind of the variable that it is bound to. *)
        let bound_shape =
          match bound_id bound with
          | Some id -> (match local_entry inner (string_of_id id) with Some { kind = Some kind; _ } -> Some (Number kind) | _ -> None)
          | None -> None in
        let rhs_ctx = { (operand ctx) with renames = returned_names bound rhs @ ctx.renames; returns = bound_shape } in
        let body_term = computation (sized_by (forget inner) bound rhs) body in
        let value = typed_discarded_choice p rhs body_term (computation rhs_ctx rhs) in
        let value = retain_binding_carrier ctx bound_shape p rhs body_term value in
        if binding_pattern p then G.Bind (p, value, body_term)
        else
          let base = match register_read rhs with
            | Some reg -> register_value_name (env_of rhs) reg
            | None -> "matched_value" in
          let name = fresh ctx ~uses:[rhs; body] base in
          G.Bind (G.Variable name, value, G.Case (G.Name name, [p, body_term]))

(* Preserve carriers across an effectful binding when its branches leave
   the type of their successful result open. *)
and retain_binding_carrier ctx shape pattern rhs body value =
  let env = env_of rhs and typ = typ_of rhs in
  let fixed_word typ =
    Option.fold ~none:false ~some:(fun width -> Big_int.greater width Big_int.zero)
      (Option.bind (word_width env typ) Types.branch_constant) in
  let rec map_pure_result annotate = function
    | G.Apply (G.Library "pure", [result]) -> pure (annotate result)
    | G.Bind (pattern, action, rest) -> G.Bind (pattern, action, map_pure_result annotate rest)
    | G.Let (pattern, value, rest) -> G.Let (pattern, value, map_pure_result annotate rest)
    | G.Sequence (action, rest) -> G.Sequence (action, map_pure_result annotate rest)
    | term -> term in
  let fixed_word_tuple () =
    match pattern with
    | G.Tuple_pattern _ ->
        (match Type_check.Env.expand_synonyms env typ with
         | Typ_aux (Typ_tuple fields, _) -> List.for_all fixed_word fields
         | _ -> false)
    | _ -> false in
  let rec open_literal = function
    | G.Literal text | G.Apply (G.Library "of_nat", [G.Literal text]) ->
        int_of_string_opt text <> None
    | G.Let (_, _, rest) -> open_literal rest
    | G.If (_, yes, no) -> open_literal yes && open_literal no
    | G.Case (_, arms) -> List.for_all (fun (_, branch) -> open_literal branch) arms
    | _ -> false in
  let rec open_number = function
    | G.Apply (G.Library "pure", [result]) -> open_literal result
    | G.Apply (G.Library ("throw" | "fail"), _) -> true
    | G.Bind (_, _, rest) | G.Let (_, _, rest) | G.Sequence (_, rest) -> open_number rest
    | G.If (_, yes, no) -> open_number yes && open_number no
    | G.Case (_, arms) -> List.for_all (fun (_, branch) -> open_number branch) arms
    | _ -> false in
  match pattern, value with
  | _, (G.If _ | G.Case _) when not ctx.early && not ctx.escaping &&
      (fixed_word typ || fixed_word_tuple ()) ->
      G.Ascription (value, "machine (" ^ Types.typ typ ^ ")")
  | G.Variable _, (G.If _ | G.Case _)
    when not ctx.early && not ctx.escaping && is_integer env typ && open_number value ->
      let kind = match shape with Some (Number kind) -> kind | _ -> kind_of_typ env typ in
      let carrier = match kind with Natural -> "ℕ" | Integer -> Types.library "integer" in
      G.Ascription (value, "machine " ^ carrier)
  | G.Tuple_pattern _, _ -> map_pure_result (ascribe_tuple_subranges env typ) value
  | G.Variable name, _ when fixed_word typ ->
      map_pure_result (fun result ->
        if ambiguous result && open_word_width name body then G.Ascription (result, Types.typ typ)
        else result) value
  | _ -> value

(* A temporary holding the result of a computation, named after the
   register it reads or the function that computes it. *)
and temporary ctx bound id rhs body =
  let env = env_of rhs in
  let register = register_read rhs in
  let base = match register with Some reg -> register_value_name env reg | None -> computed_name ctx ~uses:[body] rhs in
  (* The result of a call of a variable, of which another result of the
     callee is in scope, is named after that variable: [operand1_int]. *)
  let rec call (E_aux (aux, _)) = match aux with E_app (f, arguments) -> Some (f, arguments) | E_typ (_, e) -> call e | _ -> None in
  let rec variable (E_aux (aux, _)) =
    match aux with
    | E_id x -> (match local_entry ctx (string_of_id x) with Some { term = G.Name n; _ } -> Some (unmarked n) | _ -> None)
    | E_typ (_, e) -> variable e
    | _ -> None in
  let result = unmarked base in
  let result = if String.starts_with ~prefix:"asl_" result then String.sub result 4 (String.length result - 4) else result in
  let alternative =
    match (register, call rhs) with
    | None, Some (_, arguments) -> Option.map (fun x -> mark (x ^ "_" ^ result)) (List.find_map variable arguments)
    | _ -> None in
  let rec rival (E_aux (aux, _) as exp) =
    match (aux, call rhs) with
    | E_internal_plet (P_aux ((P_id t | P_typ (_, P_aux (P_id t, _))), _), other, rest), Some (f, _) ->
        (is_temporary (string_of_id t)
         && (match call other with Some (g, _) -> Ast_compare.Id.compare f g = 0 | None -> false)
         && occurs (string_of_id id) rest)
        || rival other || rival rest
    | (E_internal_plet (_, a, b) | E_let (_, a, b)), _ -> rival a || rival b
    | E_block es, _ -> List.exists rival es
    | E_typ (_, e), _ | E_internal_return e, _ -> rival e
    | _ -> ignore exp; false in
  let prefer = alternative <> None && (List.mem (unmarked base) ctx.by_argument || rival body) in
  let naming = match register with Some reg -> rereading ctx reg | None -> ctx in
  let name = fresh naming ~uses:[body] ?alternative ~prefer base in
  let ctx = if Some name = alternative then { ctx with by_argument = unmarked base :: ctx.by_argument } else ctx in
  let kind =
    if not (is_integer env (typ_of rhs)) then None else
    Some (match register with
      | Some reg -> stored_number_kind (Type_check.Env.get_register reg env)
      | None -> kind_of_typ env (typ_of rhs)) in
  let sail = string_of_id id in
  let inner = bind ctx sail name kind in
  let inner = match bound_kid bound with Some kid -> with_size inner sail kid | None -> inner in
  let body_term =
    match register with
    | Some reg -> computation { inner with read = (string_of_id reg, G.Name name) :: inner.read } body
    | None -> computation (forget inner) body in
  let rhs_ctx = { (operand ctx) with returns = Option.map (fun kind -> Number kind) kind } in
  let value = typed_discarded_choice (G.Variable name) rhs body_term (computation rhs_ctx rhs) in
  let value = retain_binding_carrier ctx rhs_ctx.returns (G.Variable name) rhs body_term value in
  G.Bind (G.Variable name, value, body_term)

(* The kind of an integer that a computation ends in: the kind of the
   result that it is made, where it is in the position of one, and
   otherwise its own. *)
and wanted_kind ctx exp =
  match ctx.returns with
  | Some (Number kind) -> kind
  | _ -> kind_of_typ (env_of exp) (typ_of exp)

and effectful_call ctx exp f arguments =
  let name = string_of_id f in
  let control = not (direct_call f)
    && List.mem name ["assert"; "early_return"; "foreach#"; "while#t"; "until#t"; "while#"; "until#"] in
  if not control && List.exists effectful arguments then
    (* Selected platform queries can introduce effects below an application
       which Sail had already rewritten as pure. Name these operands in
       their original order before calling the function. The lazy Boolean
       operators are handled separately by [statement]. *)
    let (E_aux (_, call_annot)) = exp in
    evaluate_operands ctx arguments (fun ctx arguments ->
      let call = E_aux (E_app (f, arguments), call_annot) in
      if pure_function f then continued ctx (result ctx call)
      else effectful_call ctx call f arguments)
  else
  match (name, arguments) with
  | "__deref", [reference] when not (model_owned f)
      && Type_check.Env.is_extern f (env_of exp) "lem"
      && Type_check.Env.get_extern f (env_of exp) "lem" = "reg_deref" ->
      (match register_payload reference with
       | None -> unsupported "a register dereference without a lens"
       | Some stored_type ->
           let read = library "read_register" [value ctx reference] in
           let kind = stored_number_kind stored_type in
           if not (is_integer (env_of exp) stored_type) || kind = wanted_kind ctx exp then read
           else
             let result = mark "register_value" in
             G.Bind (G.Variable result, read, pure (coerce (wanted_kind ctx exp) (G.Name result, kind))))
  | _ when direct_call f ->
      let call = model_call ctx exp f arguments in
      (match Hashtbl.find_opt callees (string_of_id f) with
       | Some callee when callee.effectful && is_integer (env_of exp) (typ_of exp) &&
                          callee.result_kind <> wanted_kind ctx exp ->
           let result = mark "numeric_result" in
           let converted = coerce (wanted_kind ctx exp) (G.Name result, callee.result_kind) in
           G.Bind (G.Variable result, call, pure converted)
       | _ -> call)
  | name, [argument] when Hashtbl.mem word_choice_externals name ->
      if not (is_unit_typ (typ_of argument)) || effectful argument || returns_early argument then
        unsupported "a nontrivial argument of the word choice %s" name;
      (match word_width (env_of exp) (typ_of exp) with
       | Some width when Option.is_some (get_nexp_constant (nexp_simp (Types.expand width))) ->
           let choice = G.Ascription (G.Library "unknown", "machine (" ^ Types.typ (typ_of exp) ^ ")") in
           if is_unit_return argument then choice else
             G.Let (G.Wildcard, value (operand ctx) argument, choice)
       | _ -> unsupported "the word choice %s without a fixed word result" name)
  | "assert", condition :: _ -> assertion (testing ctx condition []) (test_of condition)
  | name, _ when Hashtbl.mem unsupported_memory_outcomes name ->
      unsupported "the memory outcome %s, whose source or signature is not the supported concurrency interface" name
  | name, _ when Hashtbl.mem unsupported_events name ->
      unsupported "the outcome %s, %s" name (Hashtbl.find unsupported_events name)
  | name, _ when Hashtbl.mem events name ->
      (* An event reported to the environment. *)
      if List.exists (fun argument -> effectful argument || returns_early argument) arguments then
        unsupported "an effectful argument of event %s" name;
      let payload = Hashtbl.find events name in
      let event = G.Name (constructor_name name) in
      let translate typ argument =
        match stored_shape (env_of exp) typ with
        | Some shape -> shaped ctx shape argument
        | None -> value ctx argument in
      let term = match arguments, payload with
        | ([] | [_]), _ when is_unit_typ payload -> event
        | [argument], _ -> G.Apply (event, [translate payload argument])
        | arguments, Typ_aux (Typ_tuple types, _) when List.length types = List.length arguments ->
            G.Apply (event, [G.Tuple (List.map2 translate types arguments)])
        | _ -> unsupported "arguments of event %s that do not match its payload" name in
      let operation = if List.mem name !boolean_queries then "query boolean" else "signal" in
      library operation [term]
  | "undefined_vector", [count; entry] when not (Hashtbl.mem defined "undefined_vector") ->
      (* Sail has already evaluated the element choice. Lem repeats that
         value across the vector, including when it is itself a vector. *)
      if List.exists (fun argument -> effectful argument || returns_early argument) arguments then
        unsupported "an effectful argument of undefined_vector";
      pure (vector_replicate ctx exp count entry)
  | name, _ when is_undefined name && not (Hashtbl.mem defined name) ->
      if Hashtbl.mem unimplemented_externals name then
        unsupported "the external %s, which has no translated implementation" name;
      if List.exists (fun argument -> effectful argument || returns_early argument) arguments then
        unsupported "an effectful argument of %s" name;
      (* A choice can be discarded or shadowed before its type is inferred.
         Keep the observable prompt and its concrete nonnumeric result type.
         Numeric values retain the kind inferred at their binding. *)
      let source_type = Type_check.Env.expand_synonyms (env_of exp) (typ_of exp) in
      (match source_type with
       | Typ_aux (Typ_id id, _) when name = "undefined_real" && string_of_id id = "real" ->
           (* Lem requests a real directly, without drawing choice digits. *)
           G.Library "unknown real"
       | Typ_aux (Typ_id id, _) when string_of_id id = "string" && Library.has "unknown string" ->
           G.Ascription (G.Library "unknown string", "machine " ^ Types.typ source_type)
       | _ ->
           if not (has_unspecified_value (env_of exp) source_type) then
             unsupported "an UNKNOWN value of type %s, which has no unspecified value" (string_of_typ source_type);
           let typ = Types.typ (typ_of exp) in
           if is_dynamic exp then library "unknown runtime bitvector" [dynamic_digits ctx exp]
           else if is_bounded exp then bounded_unknown ctx exp else
           if Type_check.destruct_numeric source_type = None then
             G.Ascription (G.Library "unknown", "machine " ^ (if String.contains typ ' ' then "(" ^ typ ^ ")" else typ))
           else G.Library "unknown")
  (* A memory access of Sail's concurrency interface, made of the
     environment. *)
  | ("sail_mem_read" as name), [request] when !memory_v2 && Hashtbl.mem memory_outcomes name ->
      library "read memory v2" [value ctx request]
  | ("sail_mem_write" as name), [request; bytes; tags] when !memory_v2 && Hashtbl.mem memory_outcomes name ->
      library "write memory v2" (List.map (value ctx) [request; bytes; tags])
  | "sail_mem_read", [request] ->
      let role = if contains_dynamic_word exp then "read runtime bitvector memory" else "read memory" in
      library role [value ctx request]
  | "sail_mem_write", [request] ->
      let role = if contains_dynamic_word request then "write runtime bitvector memory" else "write memory" in
      library role [value ctx request]
  | "foreach#", _ -> Control_flow.foreach translation ctx ~monadic:true arguments
  | "while#t", _ -> Control_flow.measured translation ctx ~until:false arguments
  | "until#t", _ -> Control_flow.measured translation ctx ~until:true arguments
  | "while#", _ -> Control_flow.unbounded translation ctx ~until:false arguments
  | "until#", _ -> Control_flow.unbounded translation ctx ~until:true arguments
  | _ -> model_call ctx exp f arguments

(* Bind a newly effectful operand without changing the names and types
   that the enclosing expression uses for its remaining operands. *)
and bind_operand ctx ~uses expression continue =
  if not (effectful expression) then continue ctx expression
  else match expression with
  | E_aux (E_tuple parts, annot) ->
      evaluate_operands ~uses ctx parts (fun ctx parts ->
        continue ctx (E_aux (E_tuple parts, annot)))
  | _ ->
    let id = fresh_temporary () in
    let env = env_of expression and typ = typ_of expression in
    let name = fresh ctx ~uses (computed_name ctx ~uses expression) in
    let kind = if is_integer env typ then Some (kind_of_typ env typ) else None in
    let result_ctx = { (operand ctx) with returns = Option.map (fun kind -> Number kind) kind } in
    let evaluation = computation result_ctx expression in
    let saved = E_aux (E_id id, (exp_loc expression, Type_check.mk_tannot env typ)) in
    let inner = bind (forget ctx) (string_of_id id) name kind in
    G.Bind (G.Variable name, evaluation, continue inner saved)

and evaluate_operands ?(uses = []) ctx expressions continue =
  let rec lower ctx lowered = function
    | [] -> continue ctx (List.rev lowered)
    | expression :: rest ->
        bind_operand ctx ~uses:(lowered @ expressions @ uses) expression (fun ctx expression ->
          lower ctx (expression :: lowered) rest) in
  lower ctx [] expressions

(* The statement that uses a Boolean temporary as its condition, and
   what follows it, when the temporary is used nowhere else: Sail names
   every computed condition before the statement that tests it. *)
and condition_use id body =
  let name = string_of_id id in
  let rec is_temp (E_aux (aux, _)) =
    match aux with E_id x -> string_of_id x = name | E_typ (_, inner) -> is_temp inner | _ -> false in
  let rec uses (E_aux (aux, _)) =
    match aux with
    | E_if (c, yes, no) -> is_temp c && not (occurs name yes || occurs name no)
    | E_assert (c, _) -> is_temp c
    | E_app (f, c :: _) when not (direct_call f) && string_of_id f = "assert" -> is_temp c
    | E_typ (_, inner) -> uses inner
    | _ -> false in
  match body with
  | E_aux (E_internal_plet (unit_bound, statement, rest), _)
    when is_unit_pattern unit_bound && uses statement && not (occurs name rest) -> Some (statement, Some rest)
  | statement when uses statement -> Some (statement, None)
  | _ -> None

and conjunction ctx exps =
  match List.rev_map (value ctx) exps with
  | [] -> G.Name "True"
  | last :: earlier -> List.fold_left (fun rest t -> both t rest) last earlier

(* Read each register occurrence in this test, in source order. *)
and with_reads ctx exps continue =
  let rec go ctx read_here = function
    | [] -> with_entries ctx ~collect:test_entries exps continue
    | (temp, reg) :: rest ->
        let sail = string_of_id reg in
        (* Each value already read for this test can still occur in the
           test, even when Sail's original bindings hide its name from
           the free-variable scan. *)
        let naming = if Used_names.mem sail read_here then ctx else rereading ctx reg in
        let name = fresh naming ~uses:ctx.following (register_value_name (env_of (List.hd exps)) reg) in
        let inner = bind ctx (string_of_id temp) name None in
        let read = library "read_register" [G.Name (register_lens reg)] in
        G.Bind (G.Variable name, read,
          go { inner with read = (sail, G.Name name) :: inner.read } (Used_names.add sail read_here) rest) in
  go ctx Used_names.empty (List.rev (List.fold_left (fun acc exp -> reads exp acc) [] exps))

(* A computation whose result a test uses, named after what it computes. *)
and after ctx bound rhs test continue =
  let rec expressions test rest =
    match test with
    | Plain terms -> terms @ rest
    | Both (left, right) | Either (left, right) -> expressions left (expressions right rest)
    | Negate inner -> expressions inner rest
    | After (_, term, inner) -> term :: expressions inner rest
    | Other term -> term :: rest in
  (* The earlier read can be used in a later test after [test_of] has
     moved its binding out of the source expression. *)
  let uses = expressions test ctx.following in
  match (bound_id bound, register_read rhs) with
  | Some temp, Some reg ->
      let name = fresh (rereading ctx reg) ~uses (register_value_name (env_of rhs) reg) in
      let inner = bind ctx (string_of_id temp) name None in
      G.Bind (G.Variable name, computation (operand ctx) rhs,
        continue { inner with read = (string_of_id reg, G.Name name) :: inner.read })
  | Some temp, None when is_temporary (string_of_id temp) ->
      let name = fresh ctx ~uses (computed_name ctx ~uses rhs) in
      G.Bind (G.Variable name, computation (operand ctx) rhs, continue (forget (bind ctx (string_of_id temp) name None)))
  | _ ->
      let p, inner = pattern ctx bound in
      G.Bind (p, computation (operand ctx) rhs, continue (forget inner))

(* The computation of a test's value. *)
and boolean ctx test =
  match test with
  | Plain exps -> with_reads ctx exps (fun ctx -> pure (conjunction ctx exps))
  | Both (l, r) -> branch ctx l (fun ctx -> boolean ctx r) (fun _ -> pure (G.Name "False"))
  | Either (l, r) -> branch ctx l (fun _ -> pure (G.Name "True")) (fun ctx -> boolean ctx r)
  | Negate inner ->
      let name = test_name ctx inner in
      G.Bind (G.Variable name, boolean ctx inner, pure (negated (G.Name name)))
  | After (bound, rhs, test) -> after ctx bound rhs test (fun ctx -> boolean ctx test)
  | Other exp -> computation (operand ctx) exp

(* A conditional on a test. A conjunction or disjunction is a nested
   conditional when the branch it repeats is small, and is otherwise
   computed first. *)
and branch ctx test yes no =
  let named yes no =
    let name = test_name ctx test in
    G.Bind (G.Variable name, boolean ctx test, G.If (G.Name name, yes (forget ctx), no (forget ctx))) in
  match test with
  | Plain exps -> with_reads ctx exps (fun ctx -> G.If (conjunction ctx exps, yes ctx, no ctx))
  | After (bound, rhs, test) -> after ctx bound rhs test (fun ctx -> branch ctx test yes no)
  | Negate inner -> branch ctx inner no yes
  (* The named test uses the same context as the size probe. Reuse that
     translation so a chain of compound tests does not translate each
     remaining suffix twice. *)
  | Both (l, r) ->
      let fallback = no (forget ctx) in
      if small fallback then branch ctx l (fun ctx -> branch ctx r yes no) no
      else named yes (fun _ -> fallback)
  | Either (l, r) ->
      let success = yes (forget ctx) in
      if small success then branch ctx l yes (fun ctx -> branch ctx r yes no)
      else named (fun _ -> success) no
  | Other _ -> named yes no

(* A computation run only when a test holds: [when (a && b) x] is
   [when a (when b x)]. *)
and guard ctx test body =
  match test with
  | Plain exps -> with_reads ctx exps (fun ctx -> library "when" [conjunction ctx exps; body ctx])
  | Both (l, r) -> guard ctx l (fun ctx -> guard ctx r body)
  | After (bound, rhs, test) -> after ctx bound rhs test (fun ctx -> guard ctx test body)
  | Either _ | Negate _ | Other _ ->
      let name = test_name ctx test in
      G.Bind (G.Variable name, boolean ctx test, library "when" [G.Name name; body (forget ctx)])

(* An assertion of a test: [assert (a && b)] is [assert a ≫ assert b]. *)
and assertion ctx test =
  match test with
  | Plain exps -> with_reads ctx exps (fun ctx -> G.Apply (G.Library "assert", [conjunction ctx exps]))
  | Both (l, r) -> G.Sequence (assertion ctx l, assertion (forget ctx) r)
  | After (bound, rhs, test) -> after ctx bound rhs test (fun ctx -> assertion ctx test)
  | Either _ | Negate _ | Other _ ->
      let name = test_name ctx test in
      G.Bind (G.Variable name, boolean ctx test, G.Apply (G.Library "assert", [G.Name name]))

(* A name for the value of a test that is computed first: after the
   register or function it reads, if it only reads one. *)
and test_name ctx test =
  match test with
  | Negate test -> test_name ctx test
  | After (_, _, test) -> test_name ctx test
  | Other exp ->
      (match (register_read exp, callee_of exp) with
       | Some reg, _ -> truth_name ctx ~uses:ctx.following (Some (register_lens reg))
       | None, Some f when not (List.mem f ["and_bool"; "or_bool"; "not_bool"]) ->
           let name = result_name f in
           if Naming.global name then truth_name ctx ~uses:ctx.following (Some name) else mark name
       | _ -> truth_name ctx ~uses:ctx.following None)
  | Plain _ | Both _ | Either _ -> truth_name ctx ~uses:ctx.following None

(* A translated term, with the owners of the library declarations it uses
   imported. *)
let finished term = List.iter use (G.libraries term); term

let early_body ctx body = Control_flow.early_body translation ctx body

let escaping_body ctx body = Control_flow.escaping_body translation ctx body

let partial_body body = finished (Control_flow.partial_body body)

(* Local names. Each local takes its own name unless a use of a
   definition or library declaration of that name lies in its scope, which
   it would hide: then it is named with [_value] after it, as [edscr_value]
   beside the lens [edscr]. A local that Sail and the library name alike
   with a use of both in scope is refused rather than numbered. *)

(* Whether a term uses, outside the scope of a local of the name, a
   definition or library declaration spelled [name]; with [~locals], a
   plain [Name] is a use of a local, and only library declarations
   count. *)
let rec uses ~locals name term =
  let go = uses ~locals name in
  let under p t = not (List.mem name (Simplify.pattern_names p)) && go t in
  match term with
  | G.Name x -> (not locals) && x = name
  | G.Library role -> Library.text role = name
  | G.Literal _ -> false
  | G.Apply (f, arguments) -> go f || List.exists go arguments
  | G.Infix (_, l, r) | G.Sequence (l, r) -> go l || go r
  | G.Prefix (_, _, t) | G.Ascription (t, _) -> go t
  | G.Tuple parts | G.List parts -> List.exists go parts
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> go a || go b || go c
  | G.Bit_read (a, b) -> go a || go b
  | G.Subrange_update (a, b, c, d) -> List.exists go [a; b; c; d]
  | G.Let (p, v, body) | G.Bind (p, v, body) -> go v || under p body
  | G.Case (scrutinee, arms) -> go scrutinee || List.exists (fun (p, body) -> under p body) arms
  | G.Lambda (parameters, body) -> List.for_all (fun p -> not (List.mem name (Simplify.pattern_names p))) parameters && go body
  | G.Interval (low, high, _) -> go low || go high

let rec rename_pattern old fresh = function
  | G.Variable x when x = old -> G.Variable fresh
  | G.Variable _ | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern as p -> p
  | G.List_cons_pattern (head, tail) -> G.List_cons_pattern (rename_pattern old fresh head, rename_pattern old fresh tail)
  | G.Tuple_pattern parts -> G.Tuple_pattern (List.map (rename_pattern old fresh) parts)
  | G.Constructor_pattern (c, parts) -> G.Constructor_pattern (c, List.map (rename_pattern old fresh) parts)
  | G.Alternatives choices -> G.Alternatives (List.map (rename_pattern old fresh) choices)

(* A term with the free Simplify.occurrences of the local [old] renamed. *)
let rec rename old fresh term =
  let go = rename old fresh in
  let under p t = if List.mem old (Simplify.pattern_names p) then t else go t in
  match term with
  | G.Name x when x = old -> G.Name fresh
  | G.Name _ | G.Library _ | G.Literal _ -> term
  | G.Apply (f, arguments) -> G.Apply (go f, List.map go arguments)
  | G.Infix (op, l, r) -> G.Infix (op, go l, go r)
  | G.Sequence (l, r) -> G.Sequence (go l, go r)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, go t)
  | G.Ascription (t, typ) -> G.Ascription (go t, typ)
  | G.Tuple parts -> G.Tuple (List.map go parts)
  | G.List parts -> G.List (List.map go parts)
  | G.If (c, y, n) -> G.If (go c, go y, go n)
  | G.Subrange (a, b, c) -> G.Subrange (go a, go b, go c)
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (go a, go b, go c, go d)
  | G.Bit_read (a, b) -> G.Bit_read (go a, go b)
  | G.Bit_update (a, b, c) -> G.Bit_update (go a, go b, go c)
  | G.Update (a, b, c) -> G.Update (go a, go b, go c)
  | G.Let (p, v, body) -> G.Let (p, go v, under p body)
  | G.Bind (p, v, body) -> G.Bind (p, go v, under p body)
  | G.Case (scrutinee, arms) -> G.Case (go scrutinee, List.map (fun (p, body) -> (p, under p body)) arms)
  | G.Lambda (parameters, body) ->
      G.Lambda (parameters, if List.exists (fun p -> List.mem old (Simplify.pattern_names p)) parameters then body else go body)
  | G.Interval (low, high, closed) -> G.Interval (go low, go high, closed)

(* The name of a local over its scope. *)
let final_name local scope =
  let n = String.length local and k = String.length marker in
  let marked = n > k && String.sub local (n - k) k = marker in
  let plain = if marked then String.sub local 0 (n - k) else local in
  if not (uses ~locals:(not marked) plain scope) then plain
  else
    let named = plain ^ "_value" in
    if Naming.global named || uses ~locals:false named scope then
      unsupported "a local %s, whose names %s and %s the definitions in its scope have" plain plain named
    else named

(* The locals a pattern binds, named over their scope. *)
let resolve_bound p scope =
  List.fold_left (fun (p, scope) local ->
    let name = final_name local scope in
    if name = local then (p, scope) else (rename_pattern local name p, rename local name scope))
    (p, scope) (Simplify.pattern_names p)

let rec resolve term =
  match term with
  | G.Name _ | G.Library _ | G.Literal _ -> term
  | G.Apply (f, arguments) -> G.Apply (resolve f, List.map resolve arguments)
  | G.Infix (op, l, r) -> G.Infix (op, resolve l, resolve r)
  | G.Sequence (l, r) -> G.Sequence (resolve l, resolve r)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, resolve t)
  | G.Ascription (t, typ) -> G.Ascription (resolve t, typ)
  | G.Tuple parts -> G.Tuple (List.map resolve parts)
  | G.List parts -> G.List (List.map resolve parts)
  | G.If (c, y, n) -> G.If (resolve c, resolve y, resolve n)
  | G.Subrange (a, b, c) -> G.Subrange (resolve a, resolve b, resolve c)
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (resolve a, resolve b, resolve c, resolve d)
  | G.Bit_read (a, b) -> G.Bit_read (resolve a, resolve b)
  | G.Bit_update (a, b, c) -> G.Bit_update (resolve a, resolve b, resolve c)
  | G.Update (a, b, c) -> G.Update (resolve a, resolve b, resolve c)
  | G.Let (p, v, body) -> let p, body = resolve_bound p (resolve body) in G.Let (p, resolve v, body)
  | G.Bind (p, v, body) -> let p, body = resolve_bound p (resolve body) in G.Bind (p, resolve v, body)
  | G.Case (scrutinee, arms) -> G.Case (resolve scrutinee, List.map (fun (p, body) -> resolve_bound p (resolve body)) arms)
  | G.Lambda (parameters, body) ->
      let parameters, body =
        List.fold_right (fun p (done_, body) -> let p, body = resolve_bound p body in (p :: done_, body))
          parameters ([], resolve body) in
      G.Lambda (parameters, body)
  | G.Interval (low, high, closed) -> G.Interval (resolve low, resolve high, closed)

let resolve_definition parameters term =
  List.fold_right (fun parameter (done_, term) ->
    let name = final_name parameter term in
    (name :: done_, if name = parameter then term else rename parameter name term))
    parameters ([], resolve term)

let value ctx exp = finished (Simplify.simplify (result ctx exp))

let computation ctx exp = finished (Simplify.simplify (computation ctx exp))

let register_initialization ctx id stored_type exp =
  let env = env_of exp in
  with_entries ctx ~collect:entries [exp] (fun ctx ->
    bind_operand ctx ~uses:[] exp (fun ctx value ->
      library "write_register" [G.Name (register_lens id); register_contents ctx env stored_type value]))
  |> Simplify.simplify |> finished

let changed_widths call sail =
  consult sail;
  match Hashtbl.find_opt callees sail with
  | Some { changes = _ :: _ as changes; _ } ->
      let widths =
        Ast_compare.KBindings.fold (fun kid arg found ->
          match arg with A_aux (A_nexp at, _) -> Ast_compare.KBindings.add kid at found | _ -> found)
          (instantiation call sail) Ast_compare.KBindings.empty in
      List.map (fun (_, stands_for) -> nexp_simp (subst_kids_nexp widths stands_for)) changes
  | _ -> []
