(** A parser for the concrete syntax of types and terms.  Parsing builds a
    preterm while inferring types by unification; the result is then built
    into a genuine term by the kernel's checked constructors, so the parser
    is not trusted.

    Every operator, binder and symbol, the logic's own included, is a
    {!Notation} declaration, so a module that declares constants and gives
    them notation extends what can be read here. *)

[@@@warning "+4"]

open Kernel

include Parse_types

open Parse_session
open Parse_terms
open Parse_statements
open Parse_datatypes
open Parse_definitions

(** Located readers preserve the caller's document identity and byte offsets.
    String readers are convenience entry points for explicit ML construction.
    A refusal of the input becomes its diagnostic; any other exception, such
    as a caller's [Invalid_argument] or {!Internal_error.Violated}, is no
    verdict on the input and propagates. *)
let read input action =
  try Ok (action ()) with
  | Callback_guard.Raised (error, backtrace) -> reraise_callback error backtrace
  | Rejected diagnostic | Diagnostic.Rejected diagnostic | Lexer.Error diagnostic -> Error diagnostic
  | Failure message | Kernel.Refused message | Refusal.Refused message ->
      Error (Diagnostic.error ~code:Diagnostic.Parse_input ~phase:Diagnostic.Parsing input message)

let text_input text = Source.whole (Source.make ~uri:"<input>" ~version:0 text)

(* A command's form refused at the token where it goes wrong, the end of the
   input if that is where. *)
let expected_at (lexed : lexed) index message =
  let range = if index < Array.length lexed.tokens then lexed.tokens.(index).range else lexed.finish in
  raise (Rejected (Diagnostic.error ~code:Diagnostic.Parse_expected ~phase:Diagnostic.Parsing range message))

(* How many of an import's words, after any [open], agree with one of its
   forms: the next is where it goes wrong. *)
let import_agrees words =
  let word expected = function Ident text -> String.equal text expected | Tyvar_tok _ | Sym _ | Quoted _ | Eof -> false in
  let name = function Ident _ -> true | Tyvar_tok _ | Sym _ | Quoted _ | Eof -> false in
  let forms = [[word "import"; name; word "as"; name; word "public"]; [word "import"; name; word "public"]] in
  let rec agree form words = match form, words with
    | check :: form, word :: words when check word -> 1 + agree form words
    | _ -> 0 in
  List.fold_left (fun most form -> max most (agree form words)) 0 forms

let value = function Ok value -> value | Error diagnostic -> Refusal.refuse (Diagnostic.to_string diagnostic)

let observed callback occurrences result =
  (match result with Ok _ -> Option.iter (fun report -> report (List.map (fun occurrence -> occurrence ()) (List.rev !occurrences))) callback | Error _ -> ());
  result

(* A session reading [input] by [run], whose written applications can have
   other text read in their place (Parse_types.written): the
   whole source is read again by [run], with the text spliced in, in a
   session that keeps what it elaborates where the replaced term was.
   [run] is given how ranges of the source move in the rewritten one, which
   it applies to those it was handed already located, or [None] when it
   reads the source as written; only then does it report to its caller. *)
let reading context cancelled (input : Source.range) run =
  let reread ~(outer : Source.range) (place : Source.range) text =
    let source = input.source in
    if Source.identity outer.source <> Source.identity source || Source.identity place.source <> Source.identity source then []
    else
      let written = Source.text source in
      let rewritten = Source.make ~uri:(Source.uri source) ~version:(Source.version source)
          (String.sub written 0 place.start ^ text
           ^ String.sub written place.stop (String.length written - place.stop)) in
      let moved = String.length text - (place.stop - place.start) in
      let relocate (range : Source.range) =
        let shift offset = if offset <= place.start then offset else offset + moved in
        Source.range rewritten (shift range.start) (shift range.stop) in
      let session = start_session ~cancelled ~probe:(relocate outer) context in
      match read (relocate input) (fun () -> run session (Some relocate) (relocate input)) with
      | Error _ -> []
      | Ok _ ->
          let terms = List.rev_map (fun probe -> probe ()) !(session.probes) in
          if List.mem None terms then [] else List.filter_map Fun.id terms in
  let session = start_session ~cancelled ~reread context in
  session, read input (fun () -> run session None input)

let parse_type_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences input =
  let session = start_session ~cancelled:(protect_callback cancelled) context in
  read input (fun () -> parse_type_in session ?scope [] input) |> observed on_occurrences session.occurrences

let parse_type_in context ?scope pending text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> parse_type_in session ?scope pending input) |> value

let parse_type context ?scope text = parse_type_range context ?scope (text_input text) |> value

let parse_types_in context ?scope pending text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> parse_types_in session ?scope pending input) |> value

let parse_term_range context ?scope ?fixed ?assumptions ?abbreviations ?expected ?(cancelled = fun () -> false) ?on_occurrences input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_term session ?scope ?fixed ?assumptions ?abbreviations ?expected input) in
  result |> observed on_occurrences session.occurrences

let symbols (context : Syntax_context.t) ~scope =
  Math_syntax.lexicon_symbols (Math_syntax.lexicon (Notation.in_scope scope context.notation))

let reads_as_term ?(cancelled = fun () -> false) (context : Syntax_context.t) ?(scope = Namespace.empty) input =
  match Math_syntax.parse_term ~cancelled:(protect_callback cancelled) (Notation.in_scope scope context.notation) input with
  | Ok _ -> true
  | Error _ -> false
  | exception Callback_guard.Raised (error, backtrace) -> reraise_callback error backtrace
  | exception Lexer.Error _ -> false

let parse_prop_range context ?scope ?fixed ?assumptions ?abbreviations ?(cancelled = fun () -> false) ?on_occurrences input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_term session ?scope ?fixed ?assumptions ?abbreviations ~expected:Kernel.prop_type input) in
  result |> observed on_occurrences session.occurrences

let parse_term context ?scope ?fixed ?assumptions ?abbreviations ?expected text = parse_term_range context ?scope ?fixed ?assumptions ?abbreviations ?expected (text_input text) |> value

let parse_prop context ?scope ?fixed ?assumptions ?abbreviations text = parse_prop_range context ?scope ?fixed ?assumptions ?abbreviations (text_input text) |> value

let parse_datatype context ?scope text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> let spec, _, _ = read_datatype session ?scope input in spec) |> value

let parse_codata context ?scope text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> read_codata session ?scope input) |> value

let parse_cofun context ?scope text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> read_cofun session ?scope input) |> value

let parse_definition context ?scope text =
  let session = start_session context in
  let input = text_input text in
  (* The keyword the caller wrote selects the shape their equations must have,
     exactly as it does in a theory document. *)
  read input (fun () ->
      let lexed = lex ~scope:(Option.value ~default:Namespace.empty scope) context.Syntax_context.notation input in
      let keyword = match word_text (view lexed 0) with Some "def" -> "def" | _ -> "fun" in
      fst (read_definition session ~lexed ?scope ~keyword input)) |> value

let parse_function context ?scope text =
  let session = start_session context in
  let input=text_input text in
  read input (fun()->fst (read_match_definition session ?scope input)) |> value

let parse_open context scope text =
  let input = text_input text in
  (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
  read input (fun () ->
      let lexed = lex ~scope context.Syntax_context.notation input in
      (match leading lexed 3 with
       | [Ident "open"; Ident name; Eof] -> Namespace.open_namespace (Ident.of_string name) scope
       | Ident "open" :: Ident _ :: _ -> expected_at lexed 2 "expected the end after the namespace path"
       | Ident "open" :: _ -> expected_at lexed 1 "expected a namespace path after open"
       | _ -> expected_at lexed 0 "expected open followed by a namespace path") [@warning "-4"]) |> value

let parse_relation context ?scope text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> read_relation session ?scope input) |> value

let parse_specification_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences ?on_defaults input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_specification session ?scope input) in
  let result = result |> observed on_occurrences session.occurrences in
  (* Only this combination of outcomes has anything to report. *)
  (match result, !(session.declared_defaults) with
   | Ok _, Some declared -> Option.iter (fun report -> report declared) on_defaults
   | _ -> ()) [@warning "-4"];
  result

let parse_instance_header_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_instance_header session ?scope input) in
  result |> observed on_occurrences session.occurrences

let parse_quotient_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_quotient session ?scope input) in
  result |> observed on_occurrences session.occurrences

let parse_class context ?scope text =
  let session = start_session context in
  let input = text_input text in
  read input (fun () -> read_class session ?scope input) |> value

(* Whether a codata header ends in [=], introducing constructors, rather
   than in [where], introducing observations. *)
let constructor_form header =
  (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
  let rec scan = (function
    | Sym "=" :: _ -> true
    | (Ident "where" | Eof) :: _ | [] -> false
    | _ :: rest -> scan rest) [@warning "-4"] in
  scan header

(* Codata observed only by one layer of a datatype, in which the codata
   stands only directly as a field, is what the constructor form declares,
   so it is written in that form: the observation form is for codata with
   several observations, or one the constructor form cannot express. *)
let refuse_layer_observation (context : Syntax_context.t) input (spec : Codata_spec.t) =
  (* Only this form of observation result is relevant here. *)
  ((match spec.observations with
  | [ { result = Nested { parameter; body }; _ } ] ->
      (match body with
       | Type_application ({ name; _ }, _, _) ->
           (match List.assoc_opt (Ident.of_string name) (Datatype_registry.datatypes context.datatypes) with
            | Some datatype ->
                let instance = Syntax.type_match datatype.ty body [] in
                let rec fields ty = match Syntax.as_function_type ty with
                  | Some (domain, range) -> domain :: fields range
                  | None -> [] in
                let field_types = List.concat_map (fun (constructor : Datatype_registry.constructor) ->
                    fields (substitute_types instance (type_of constructor.constant))) datatype.constructors in
                let rec holds ty = type_equal ty parameter || match ty with
                  | Type_application (_, arguments, _) -> List.exists holds arguments
                  | Type_variable _ -> false in
                if List.exists (type_equal parameter) field_types
                   && List.for_all (fun ty -> type_equal ty parameter || not (holds ty)) field_types then
                  let constructors = List.map (fun (constructor : Datatype_registry.constructor) ->
                      Ident.basename constructor.name) datatype.constructors in
                  refused input (Printf.sprintf
                    "codata %s observes only a layer of the datatype %s: declare it with constructors instead, \
                     as codata %s = %s …, whose layer the declaration makes"
                    (Ident.basename spec.name) name
                    (String.concat " " (Ident.basename spec.name :: spec.parameters))
                    (String.concat " | " constructors))
            | None -> ())
       | Type_variable _ -> ())
  | _ -> ()) [@warning "-4"])

let parse_command_range context ?(scope = Namespace.empty) ?fixed ?(termination = false) ?(cancelled = fun () -> false) ?on_occurrences ?on_members ?registered input =
  let cancelled = protect_callback cancelled in
  let on_members = Option.map protect_callback on_members in
  let registered = Option.map protect_callback registered in
  let session, result = reading context cancelled input (fun session relocated input ->
    (* Reading the source again reports nothing to the caller. *)
    let on_members, registered = if Option.is_none relocated then on_members, registered else None, None in
    let lexed = lex ~documentation:true ~cancelled ~scope context.Syntax_context.notation input in
    (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
    defaulted session @@ (match leading lexed 7 with
    | Ident "declare" :: _ -> read_registration session ~lexed ~scope ?registered input
    | Ident "include" :: _ -> read_include session ~lexed ~scope input
    | Ident ("notation" | "syntax") :: _ ->
        let on_reference range : Notation_syntax.reference -> unit = function
          | Constant name -> occurrence session range (Constant name)
          | Type_constructor name -> occurrence session range (Type_constructor name)
          | Type_alias (name, arguments) -> occurrence session range (Type_alias (name, arguments))
          | Notation name -> occurrence session range (Notation name) in
        Command.Notation (Notation_syntax.parse ~cancelled ?fixed ~on_reference context ~scope input)
    | Ident "alias" :: _ -> Command.Type_alias (read_type_alias session ~lexed ~scope input)
    | Ident "pattern" :: _ -> Command.Pattern(read_pattern_alias session ~lexed ~scope input)
    | Ident "data" :: _ ->
        let spec, fields, deriving = read_datatype session ~lexed ~scope ?on_members input in
        Command.Type {spec; fields; deriving}
    | Ident "derivation" :: _ -> Command.Derivation (read_derivation session ~lexed ~scope ?registered input)
    | Ident "register" :: _ -> Command.Registration (read_register session ~lexed ~scope ?fixed ?registered input)
    | Ident "reflection" :: _ -> Command.Reflection (read_reflection session ~lexed ~scope ?registered input)
    | Ident "deriving" :: _ -> Command.Deriving {request = read_deriving session ~lexed ~scope ?registered input; invariance = None}
    | Ident "codata" :: _ when constructor_form (leading lexed 16) ->
        Command.Codata_view (read_codata_view session ~lexed ~scope ?on_members input)
    | Ident "codata" :: _ ->
        let spec = read_codata session ~lexed ~scope ?on_members input in
        refuse_layer_observation context input spec;
        Command.Codata spec
    | Ident "native_mapping" :: _ -> Command.Native_mapping (read_native_mapping session ~lexed ~scope ?registered input)
    | Ident "cofun" :: _ -> Command.Corec (read_cofun session ~lexed ~scope input)
    | Ident "structure" :: _ ->
        let spec, fields, deriving = read_structure session ~lexed ~scope ?on_members input in
        Command.Type {spec; fields; deriving}
    | Ident "class" :: _ -> Command.Class (read_class session ~lexed ~scope ?on_members input)
    | Ident "type" :: _ -> Command.Subtype (read_subtype session ~lexed ~scope input)
    | Ident "def" :: _ ->
        let spec, {oracle; _} = read_definition session ~lexed ~scope ?fixed ~keyword:"def" input in
        Command.Definition {spec; oracle}
    | Ident "fun" :: _ -> read_function session ~lexed ~scope ?fixed ~termination ?on_members input
    | Ident "partial" :: Ident "fun" :: _ -> Command.Partial_function (read_partial_function session ~lexed ~scope ?fixed input)
    | Ident ("inductive" | "coinductive") :: _ -> Command.Relation (read_relation session ~lexed ~scope ?on_members input)
    | (Ident "import" :: _ | Ident "open" :: Ident "import" :: _) as words ->
        (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
        let opened, words = (match words with Ident "open" :: rest -> true, rest | words -> false, words) [@warning "-4"] in
        (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
        let path, alias, public = (match words with
          | [Ident "import"; Ident path; Eof] -> path, None, false
          | [Ident "import"; Ident path; Ident "public"; Eof] -> path, None, true
          | [Ident "import"; Ident path; Ident "as"; Ident alias; Eof] -> path, Some alias, false
          | [Ident "import"; Ident path; Ident "as"; Ident alias; Ident "public"; Eof] -> path, Some alias, true
          | _ -> expected_at lexed ((if opened then 1 else 0) + import_agrees words)
                   "expected import M, optionally followed by as Alias and then public") [@warning "-4"] in
        Option.iter (fun alias -> ignore (Ident.namespace (Ident.make [alias]))) alias;
        Command.Import {path = Ident.namespace (Ident.of_string path); alias; opened; public}
    | [Ident "open"; Ident path; Eof] -> Command.Open (Ident.namespace (Ident.of_string path))
    | [Ident "hide"; Ident "pattern"; Ident name; Eof] -> Command.Hide_pattern (Ident.of_string name)
    | [Ident "ruleset"; Ident name; Eof] when not (String.contains name '.') -> Command.Rule_set (Ident.of_string name)
    | [Ident "hide"; Ident "notation"; Ident name; Eof] -> Command.Hide (Ident.of_string name)
    | [Ident "namespace"; Ident path; Ident "where"; Eof] -> Command.Namespace (Ident.block_namespace (Ident.of_string path))
    | [Ident "end"; Eof] -> Command.End
    | _ -> expected_at lexed 0 "expected alias, notation, data, derivation, deriving, structure, class, type, def, fun, inductive, coinductive, constant, axiom, import, open, namespace or end") [@warning "-4"]) in
  result |> observed on_occurrences session.occurrences

let parse_command context ?scope ?fixed text = parse_command_range context ?scope ?fixed (text_input text) |> value

let parse_statement_range context ?scope ?fixed ?assumptions ?abbreviations ?cancelled ?on_occurrences input =
  match parse_prop_range context ?scope ?fixed ?assumptions ?abbreviations ?cancelled ?on_occurrences input with
  | Error diagnostic -> Error diagnostic
  | Ok term -> read input (fun () -> Statement.make ?fixed term)

let parse_statement context ?scope ?fixed text = parse_statement_range context ?scope ?fixed (text_input text) |> value

let parse_lemma_range context ?scope ?fixed ?(cancelled = fun () -> false) ?on_occurrences ?on_assumptions ?on_obtains input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_lemma session ?scope ?fixed input) in
  let result = result |> observed on_occurrences session.occurrences in
  (match result with
   | Ok _ ->
       Option.iter (fun report -> report (List.rev !(session.assumption_ranges))) on_assumptions;
       Option.iter (fun report -> report (List.rev !(session.obtained_cases))) on_obtains
   | Error _ -> ());
  result

let parse_lemma context ?scope ?fixed text = parse_lemma_range context ?scope ?fixed (text_input text) |> value

let parse_sorts_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_sorts session ?scope input) in
  result |> observed on_occurrences session.occurrences

let parse_context_range context ?scope ?(cancelled = fun () -> false) ?on_occurrences ?parameters input =
  let session, result = reading context (protect_callback cancelled) input (fun session _ input ->
      read_lemma session ?scope ~header:(Assuming parameters) input) in
  result |> observed on_occurrences session.occurrences

let parse_context_parameters_range context ?scope ?(cancelled = fun () -> false) input =
  let read header =
    snd (reading context (protect_callback cancelled) input (fun session _ input ->
        read_lemma session ?scope ~header input)) in
  match read Inferring with
  | Ok presentation -> Ok (presentation.fixed, presentation.assumptions <> [])
  | Error diagnostic ->
      (* What the assumptions cannot say here, the reading in the parents'
         context reports; the fixes clause alone must still be read. *)
      match read Declaring with
      | Ok presentation -> Ok (presentation.fixed, true)
      | Error _ -> Error diagnostic

let parse_local_claim context ?scope ?fixed ?assumptions ?thesis ?abbreviations ?(cancelled = fun () -> false) ?on_occurrences claim range =
  let session, result = reading context (protect_callback cancelled) range (fun session relocated range ->
      let claim = match relocated with
        | None -> claim
        | Some relocate ->
            let located = List.map (fun (name, range) -> name, relocate range) in
            Proof_statement.{conclusions = located claim.conclusions; assumptions = located claim.assumptions;
                             parameters = List.map (fun (name, range) -> name, Option.map relocate range) claim.parameters} in
      read_local session ?scope ?fixed ?assumptions ?thesis ?abbreviations claim range) in
  result |> observed on_occurrences session.occurrences

let parse_local_range context ?scope ?fixed ?assumptions ?thesis ?abbreviations ?cancelled ?on_occurrences ?name range =
  match Proof_statement.parse ?name ?cancelled range with
  | Error diagnostic -> Error diagnostic
  | Ok claim -> parse_local_claim context ?scope ?fixed ?assumptions ?thesis ?abbreviations ?cancelled ?on_occurrences claim range
