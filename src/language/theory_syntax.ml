(** Command boundaries are structural; quoted fragments and balanced
    parentheses and braces cannot accidentally terminate a declaration or a
    proof script. *)
type declaration_kind = Data | Codata | Structure | Class | Type | Definition | Function | Inductive | Coinductive | Notation | Attributes | Include
  | Pattern | Alias | Native_mapping | Derivation | Deriving | Reflection | Registration | Rule_set

[@@@warning "+4"]

type grade_bound = { world : World.t; site : Source.range }

type role = Lemma | Theorem | Proposition | Corollary | Example

let roles = [Lemma, "lemma"; Theorem, "theorem"; Proposition, "proposition"; Corollary, "corollary"; Example, "example"]

let role_name role = List.assoc role roles

type lemma = {
  role : role;
  name : Ident.t;
  attributes : Attribute.t list;
  statement : Source.range;
  bound : grade_bound option;
  proof : Proof_text.t;
}

type specification = { declaration : Source.range; attributes : Attribute.t list; bound : grade_bound option; proof : Proof_text.t }

type recursive_function = {
  declaration : Source.range;
  relation : Source.range;
  bound : grade_bound option;
  proof : Proof_text.t;
}
(** A function with a checked termination proof. The relation compares tuples
    of explicit arguments, with the recursive input first. *)


type quotient = { declaration : Source.range; bound : grade_bound option; proof : Proof_text.t }

type ml = { name : Ident.t; interface : Source.range; implementation : Source.range }

(** Document headings structure presentation without opening a logical scope. *)
type section_level = Section | Subsection | Subsubsection

type locale_parent = {
  prefix : Ident.t;
  labelled : bool;
      (** Written with its prefix, as [Left: Assumed p] is; an unlabelled
          parent's members are seen as the locale's own. *)
  locale : Ident.t;
  type_arguments : (string * Source.range) list;
  arguments : Source.range list;
  range : Source.range;
}
(** One prefixed locale instance inherited by a locale declaration. *)

type fact_binding = { name : Ident.t; attributes : Attribute.t list; facts : Source.range }
type locale_declaration = { name : Ident.t; parents : locale_parent list; context : Source.range; opening : bool }
type interpretation = {
  prefix : Ident.t;
  locale : Ident.t;
  type_arguments : (string * Source.range) list;
  arguments : Source.range list;
  classes : Source.range option;
  bound : grade_bound option;
  proof : Proof_text.t;
  sublocale : bool;
}
type macro = { name : Ident.t; script : Proof_script.t }

type command = { node : node; range : Source.range; documentation : Documentation.block option; pragmas : Pragma.t list }

and node =
  | Declaration of declaration_kind * Source.range
  | Scope of Command.t
  | Import of { path : Ident.t; alias : string option; opened : bool; public : bool }
  | Lemma of lemma
  | Notepad of Proof_text.t
  | Lemmas of fact_binding
  | Locale of locale_declaration
  | Context of Ident.t
  | Bundle of { name : Ident.t; declarations : Source.range list }
  | Interpretation of interpretation
  | Specification of specification
  | Instance of instance
  | Quotient of quotient
  | Proved_deriving of quotient
  | Recursive_function of recursive_function
  | Corecursive_function of specification
  | ML of ml
  | Method of { name : Ident.t; implementation : Ident.t }
  | Macro of macro
  | Heading of section_level * string

and instance = { declaration : Source.range; definitions : command list; bound : grade_bound option; proof : Proof_text.t }

type import = { path : Theory_name.t; site : Source.range; public : bool }

type t = {
  source : Source.t;
  name : Theory_name.t;
  imports : import list;
  documentation : Documentation.block option;
  theory_links : string list;
  pragmas : Pragma.t list;
  commands : command list;
}

let extent (command : command) =
  let starts = Option.to_list (Option.map (fun block -> (Documentation.span block).start) command.documentation)
    @ List.map (fun (pragma : Pragma.t) -> pragma.range.start) command.pragmas in
  Source.range command.range.source (List.fold_left min command.range.start starts) command.range.stop

let imports_only (document : t) =
  List.for_all (fun (command : command) ->
      (* Anything added to the language that is not one of these two is a
         command that makes the document more than its imports. *)
      (match command.node with
       | Import _ | Heading _ -> true
       | _ -> false) [@warning "-4"]) document.commands

let runs_embedded_ocaml = function
  | ML _ | Method _ -> true
  | Declaration _ | Scope _ | Import _ | Lemma _ | Notepad _ | Lemmas _ | Locale _ | Context _ | Bundle _ | Interpretation _
  | Specification _ | Instance _ | Quotient _ | Proved_deriving _ | Recursive_function _ | Corecursive_function _ | Macro _ | Heading _ -> false

let proofs (command : command) = match command.node with
  | Notepad body -> [body]
  | Lemma lemma -> [lemma.proof]
  | Specification spec -> [spec.proof]
  | Instance instance -> [instance.proof]
  | Quotient quotient | Proved_deriving quotient -> [quotient.proof]
  | Recursive_function function_ -> [function_.proof]
  | Corecursive_function function_ -> [function_.proof]
  | Interpretation interpretation -> [interpretation.proof]
  | Declaration _ | Scope _ | Import _ | Lemmas _ | Locale _ | Context _ | Bundle _ | ML _ | Method _ | Macro _
  | Heading _ -> []

exception Rejected of Diagnostic.t

let summary ((first : Diagnostic.t), further) =
  {first with related = first.related @ List.map (fun (diagnostic : Diagnostic.t) ->
       {Diagnostic.range = diagnostic.primary; message = diagnostic.message}) further}


(** Reading a theory's tokens. *)
type reader = {
  source : Source.t;
  cancelled : unit -> bool;
  tokens : Lexer.token array;
  count : int;
  mutable cursor : int;
  eof : Source.range;
  lexical_error : Diagnostic.t option;
      (** The tokens stop before a malformed one, so a command that runs out
          of tokens fails for this reason. *)
  mutable unclosed_proof : (Source.range * Source.range) option;
      (** Set by {!boundary} when it ended a command early because a proof was
          left open: the proof it blames and where the next command begins. *)
}

(** What has been read of a theory so far. *)
type theory_reading = {
  theory_name : Ident.t;
  theory_documentation : Documentation.block option;
  theory_pragmas : Pragma.t list;
  mutable imports_read : import list;
  imported : (string, unit) Hashtbl.t;
  mutable namespaces : (string * Source.range) list;
  mutable namespace_paths : string list list;
  mutable local_namespaces : Ident.t list;
  mutable commands_read : command list;
  mutable header : bool;
      (** The header holds the theory's imports; the first other command ends
          it, and an import of another theory after that is out of place. *)
  mutable failures : Diagnostic.t list;
      (** A malformed command is reported and reading resumes at the next
          command, so that every independent error is found in one pass. *)
  mutable failed_prefix : t option;
      (** The commands before the first error, which a caller may check. *)
}

(** Where a command begins, and what was written before it. *)
type leading = {
  first : int;
  documentation : Documentation.block option;
  pragmas : Pragma.t list;
  in_header : bool;
}

let advance reader = reader.cursor <- reader.cursor + 1

(** A failure no earlier than the lexical error is reported as that error,
    since the tokens stopped there; an error earlier in the source is still
    reported as itself. *)
let earliest reader (diagnostic : Diagnostic.t) =
  match reader.lexical_error with
  | Some (lexical : Diagnostic.t) when lexical.primary.start <= diagnostic.primary.start -> lexical
  | Some _ | None -> diagnostic

let snapshot reader theory : t = {
  source = reader.source;
  name = Theory_name.of_ident theory.theory_name;
  imports = List.rev theory.imports_read;
  documentation = theory.theory_documentation;
  theory_links = [];
  pragmas = theory.theory_pragmas;
  commands = List.rev theory.commands_read;
}

let here reader = if reader.cursor = reader.count then reader.eof else reader.tokens.(reader.cursor).range

let reject ?(code = Diagnostic.Theory_syntax) range message = raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Parsing range message))

let word reader index value = index < reader.count && Lexer.spelling reader.tokens.(index) = value

let name_at reader index =
  if index < reader.count then Lexer.name_text reader.tokens.(index).kind else None

(* A parameter of a declaration: a type variable, or a name that is not reserved. *)
let is_type_parameter kind =
  Option.is_some (Lexer.type_variable_text kind)
  || Option.fold ~none:false ~some:(fun name -> not (Keywords.is_reserved name)) (Lexer.name_text kind)

let current reader = if reader.cursor < reader.count then Some reader.tokens.(reader.cursor) else None

(* Reports at the cursor what was wanted there and what stands there. *)
let wanted reader expected = reject (here reader) (Syntax_error.expected ~expected ~found:(current reader))

let expect reader text = if not (word reader reader.cursor text) then wanted reader (Syntax_error.quoted text); advance reader

let read_name reader =
  let first = reader.cursor in
  let component () =
    match name_at reader reader.cursor with
    | Some name -> advance reader; Ident.components (Ident.of_string name)
    | None -> wanted reader "an identifier" in
  let components = ref (List.rev (component ())) and steps = ref 0 in
  while word reader reader.cursor "." do
    incr steps;
    if !steps mod 256 = 0 then (
      if reader.cancelled () then raise Control_exception.Cancelled;
      Work_budget.step ());
    advance reader;
    components := List.rev_append (component ()) !components
  done;
  Ident.make (List.rev !components), Source.range reader.source reader.tokens.(first).range.start reader.tokens.(reader.cursor - 1).range.stop

let read_attributes reader =
  if not (word reader reader.cursor "[") then []
  else (
    advance reader;
    let rec attributes seen =
      let name, range = read_name reader in
      let attribute = Attribute.of_name name in
      if List.mem attribute seen then reject range ("duplicate theorem attribute " ^ Attribute.to_string attribute);
      if word reader reader.cursor "del" then
        reject (Source.range reader.source range.start reader.tokens.(reader.cursor).range.stop)
          "a theorem's attributes register it; [simp del] is written after a fun's name, to keep its equations out of the simplifier";
      let seen = attribute :: seen in
      if word reader reader.cursor "," then (advance reader; attributes seen)
      else (expect reader "]"; List.rev seen) in
    attributes [])

let namespace_name kind (name, range) =
  match List.find_opt (fun component -> not (component.[0] >= 'A' && component.[0] <= 'Z')) (Ident.components name) with
  | Some component ->
      reject range (Printf.sprintf "%s %s names a namespace, so %s must start with an uppercase letter"
                      kind (Ident.to_string name) component)
  | None -> name

(* A name the command introduces: no reserved word may be one, though
   [quotient] and [structure] may, being command words only in
   their declaration forms. *)
let introduced reader role =
  let name, range = read_name reader in
  (match Ident.components name with
   | [word] when Keywords.reserved_label word -> reject range (Keywords.misuse word role)
   | _ -> ());
  name, range

let ml_block reader =
  if reader.cursor = reader.count then wanted reader "an embedded OCaml block";
  match Lexer.ml_block_range reader.tokens.(reader.cursor).kind with
  | Some range -> advance reader; range
  | None -> wanted reader "“{ … }”"

let is_documentation reader index = index < reader.count && Lexer.is_documentation reader.tokens.(index).kind

(* A pragma stands where documentation may, at the start of its line,
   so that a [#] in a term, written after an operand, is never one. *)
let is_pragma reader index =
  Pragma.starts reader.tokens index
  && (index = 0 || String.contains (String.sub (Source.text reader.source) reader.tokens.(index - 1).range.stop
                                      (reader.tokens.(index).range.start - reader.tokens.(index - 1).range.stop)) '\n')

(* The documentation lines and pragmas from the cursor, which is left
   after them: the lines one contiguous run, and each lint allowed once. *)
let annotations reader =
  let lines = ref [] and pragmas = ref [] and interrupted = ref false in
  let rec next () =
    if is_documentation reader reader.cursor then (
      if !interrupted then
        reject reader.tokens.(reader.cursor).range "This documentation is separated from the documentation before it by a pragma; write the pragma before or after all of it.";
      lines := reader.tokens.(reader.cursor) :: !lines;
      advance reader;
      next ())
    else if is_pragma reader reader.cursor then
      match Pragma.read reader.tokens reader.cursor with
      | Error diagnostic -> raise (Rejected diagnostic)
      | Ok (pragma, after) ->
          List.iter (fun lint -> if Option.is_some (Pragma.allows lint !pragmas) then
                        reject pragma.range (Pragma.spelling lint ^ " is already allowed by a pragma before this one")) pragma.allowed;
          if !lines <> [] then interrupted := true;
          pragmas := pragma :: !pragmas;
          reader.cursor <- after;
          next () in
  next ();
  (match !lines with [] -> None | lines -> Some (Documentation.block (List.rev lines))), List.rev !pragmas

(* The first token at or after [index] that is neither documentation nor
   a pragma. *)
let rec significant reader index =
  if is_documentation reader index then significant reader (index + 1)
  else if is_pragma reader index then significant reader (Pragma.extent reader.tokens index)
  else index

(* The index after a name, its components separated by dots, at
   [index], if a name stands there. *)
let dotted_name reader index =
  let component index = match name_at reader index with
    | Some name -> not (Keywords.is_reserved name)
    | None -> false in
  if not (component index) then None
  else
    let rec extend index = if word reader index "." && component (index + 1) then extend (index + 2) else index in
    Some (extend (index + 1))

let is_command reader index =
  let following = ref (significant reader index) in
  !following < reader.count
  && not (!following > 0 && Keywords.is_continuing (Lexer.spelling reader.tokens.(!following - 1)))
  && match Lexer.name_text reader.tokens.(!following).kind with
  | Some "structure" ->
      (* [structure] also labels mathematical facts. Only its declaration
         header starts a command, never [have structure:] or a citation. *)
      let next = ref (!following + 1) in
      let component () =
        match name_at reader !next with
        | Some name when not (Keywords.is_reserved name) -> incr next; true
        | Some _ | None -> false in
      if not (component ()) then false
      else (
        while word reader !next "." do incr next; ignore (component ()) done;
        let undotted index = match name_at reader index with
          | Some name -> not (String.contains name '.')
          | None -> true in
        while !next < reader.count && is_type_parameter reader.tokens.(!next).kind && undotted !next do incr next done;
        word reader !next "=")
  | Some "quotient" ->
      (* [quotient] is also an ordinary function name. Its declaration
         form is a grade bound, or names and [=] followed by [via]
         before any other reserved word; a term never contains [via]. *)
      let next = !following + 1 in
      if word reader next "(" && word reader (next + 1) "at" then true
      else
        let rec header index seen =
          index < reader.count
          && (if is_type_parameter reader.tokens.(index).kind then header (index + 1) true
              else Lexer.symbol_text reader.tokens.(index).kind = Some "=" && seen && body (index + 1) 0)
        and body index depth = index < reader.count && match Lexer.spelling reader.tokens.(index) with
          | "via" -> depth = 0 || body (index + 1) depth
          | spelling when Keywords.bracket [] spelling <> Keywords.Plain ->
              if Keywords.bracket [] spelling = Keywords.Closes then depth > 0 && body (index + 1) (depth - 1)
              else body (index + 1) (depth + 1)
          | spelling when Option.is_some (Lexer.name_text reader.tokens.(index).kind)
                          && Keywords.is_reserved spelling && not (Keywords.is_term_keyword spelling) -> false
          | _ -> body (index + 1) depth in
        header next false
  | Some "derivation" ->
      (* [derivation] is also a label. Its declaration names a
         derivation and then its handler after [by]. *)
      (match dotted_name reader (!following + 1) with Some next -> word reader next "by" | None -> false)
  | Some "register" ->
      (* [register] also names functions and variables. Its declaration
         names a handler and then begins the bindings with [where]. *)
      (match dotted_name reader (!following + 1) with Some next -> word reader next "where" | None -> false)
  | Some "reflection" ->
      (* This word also names mathematical functions and variables and
         existing derivation fields. Require the complete declaration
         header, rather than mistaking [reflection x : prop] for one. *)
      (match dotted_name reader (!following + 1) with
       | Some next when word reader next ":" ->
           let rec header index =
             if index >= reader.count || is_documentation reader index || is_pragma reader index then false
             else if word reader index "by" then
               (match dotted_name reader (index + 1) with
                | Some after -> word reader after "where" && word reader (after + 1) "{"
                | None -> false)
             else if word reader index "=" || word reader index "}" || word reader index "where"
                  || (not (word reader (index - 1) ".") && Keywords.is_command (Lexer.spelling reader.tokens.(index))) then false
             else header (index + 1) in
           header (next + 1)
       | _ -> false)
  | Some "deriving" ->
      (* A [deriving] ending a [data] declaration continues it; the
         command names its datatype after [for]. *)
      let next = !following + 1 in
      let next =
        if word reader next "(" && word reader (next + 1) "at" then
          let rec close index = if index >= reader.count then index else if word reader index ")" then index + 1 else close (index + 1) in
          close next
        else next in
      let items =
        if word reader next "(" then
          let rec items index = match dotted_name reader index with
            | Some after when word reader after "," -> items (after + 1)
            | Some after when word reader after ")" -> Some (after + 1)
            | _ -> None in
          items (next + 1)
        else dotted_name reader next in
      (match items with Some after -> word reader after "for" | None -> false)
  | Some "pattern" ->
      (* [pattern] also names a variable, as the pattern of a match clause
         does. Its declaration names the pattern and its parameters, then
         a type after a colon and the pattern after [=], with no reserved
         word between: a term such as [[clause xs pattern c]] has none. *)
      let rec parameters index =
        match name_at reader index with
        | Some name when not (Keywords.is_reserved name) -> parameters (index + 1)
        | Some _ | None -> index in
      let rec typed index depth = index < reader.count && match Lexer.spelling reader.tokens.(index) with
        | "=" when depth = 0 -> true
        | spelling when Keywords.bracket [] spelling <> Keywords.Plain ->
            if Keywords.bracket [] spelling = Keywords.Closes then depth > 0 && typed (index + 1) (depth - 1)
            else typed (index + 1) (depth + 1)
        | spelling when Option.is_some (Lexer.name_text reader.tokens.(index).kind) && Keywords.is_reserved spelling -> false
        | _ -> typed (index + 1) depth in
      (match name_at reader (!following + 1) with
       | Some name when not (Keywords.is_reserved name) ->
           let after = parameters (!following + 2) in
           word reader after ":" && typed (after + 1) 0
       | Some _ | None -> false)
  | Some "ruleset" ->
      (* [ruleset] also names variables. Its declaration is the word and a
         simple name, alone on their line. *)
      let next = !following + 1 in
      let line index = (Source.position reader.source reader.tokens.(index).range.start).line in
      (match name_at reader next with
       | Some name -> not (String.contains name '.') && line next = line !following
                      && (next + 1 >= reader.count || line (next + 1) > line next)
       | None -> false)
  | Some "partial" ->
      (* [partial] is also a name; only [partial fun] starts a command. *)
      word reader (!following + 1) "fun"
  | Some "fun" ->
      (* [fun] may also be a literal of notation, as a programming
         language's [fun x -> e]. Its declaration names the function, with
         any marks, before the colon of its type, or opens with a grade
         bound. *)
      (* The name may be a word of the term syntax, as a datatype's
         [case] is. *)
      let next = !following + 1 in
      (word reader next "(" && word reader (next + 1) "at")
      || (let rec after index =
            if word reader index "." && Option.is_some (name_at reader (index + 1)) then after (index + 2) else index in
          Option.is_some (name_at reader next)
          && (let after = after (next + 1) in word reader after ":" || word reader after "["))
  | Some name -> Keywords.is_command name
  | None -> false

(* The column at which the line holding a token starts its text. *)
let indentation reader index =
  let text = Source.text reader.source in
  let start = reader.tokens.(index).range.start in
  let line = ref start in
  while !line > 0 && text.[!line - 1] <> '\n' && text.[!line - 1] <> '\r' do decr line done;
  let column = ref !line in
  while !column < start && (text.[!column] = ' ' || text.[!column] = '\t') do incr column done;
  !column - !line

(* Set by [boundary] when it ended a command early because a proof was
   left open: the proof it blames and where the next command begins. *)
let explain_unclosed reader diagnostic = match reader.unclosed_proof with
  | Some (proof, next) ->
      {(Diagnostic.error ~code:Diagnostic.Theory_syntax ~phase:Diagnostic.Parsing proof
          "this proof is not closed by qed before the next command")
       with related = [{Diagnostic.range = next; message = "the next command starts here"}];
            causes = [diagnostic]}
  | None -> diagnostic

(* A declaration inside a proof is a proof step, but after a missing [qed]
   a top-level [declare], [notation], [include] or [bundle] looks like one
   too. When the command ends with a proof still open, it is ended instead
   at the first such declaration after its last [qed], and the open proof
   is blamed: a [qed] closes the innermost open proof indented as it is,
   or else the innermost, so the one blamed is the one whose [qed] is
   missing by the layout. *)
let boundary reader first =
  reader.unclosed_proof <- None;
  let proof_depth = ref 0 and bundle_depth = ref 0 in
  let open_proofs = ref [] and absorbed = ref None in
  let close_proof qed =
    match List.find_opt (fun proof -> indentation reader proof = indentation reader qed) !open_proofs with
    | Some proof -> open_proofs := List.filter (( <> ) proof) !open_proofs
    | None -> (match !open_proofs with _ :: rest -> open_proofs := rest | [] -> ()) in
  (* The spelling a token stops by looks past documentation. *)
  let ahead index = let next = significant reader index in if next < reader.count then Lexer.spelling reader.tokens.(next) else "" in
  let stop ~arms:_ index =
    let spelling = ahead index in
    let local_declaration = !proof_depth > 0 &&
      (!bundle_depth > 0 || List.mem spelling ["bundle"; "declare"; "notation"; "syntax"; "include"]
       || (spelling = "type" && index > 0 && Lexer.spelling reader.tokens.(index - 1) = "notation")) in
    ((is_documentation reader index || is_pragma reader index) && significant reader index = reader.count) || (is_command reader index && not local_declaration) in
  (* The effects belong to the token itself, so a documentation token has
     none and the token it documents takes effect once. *)
  let visit index =
    let spelling = if is_documentation reader index then "" else Lexer.spelling reader.tokens.(index) in
    if is_command reader index && !absorbed = None then absorbed := Some (index, !open_proofs);
    if not (index > 0 && Lexer.spelling reader.tokens.(index - 1) = ".") then (
      if !proof_depth > 0 && spelling = "bundle" then incr bundle_depth;
      if spelling = "end" && !bundle_depth > 0 then decr bundle_depth;
      if spelling = "proof" then (incr proof_depth; open_proofs := index :: !open_proofs);
      if spelling = "qed" then (
        proof_depth := max 0 (!proof_depth - 1);
        close_proof index;
        absorbed := None)) in
  (* Only parentheses and braces nest here: a square bracket may be
     notation's own, unpaired, and the term's parser judges it. *)
  let spelling index =
    if index >= reader.count then None else if is_documentation reader index then Some "" else Some (Lexer.spelling reader.tokens.(index)) in
  let index = ref (match Fragment.scan ~cancelled:reader.cancelled ~constructs:false ~visit ~spelling ~stop first with
    | Stopped index -> index
    | Unclosed {opener; closing; stop} ->
        reject reader.tokens.(opener).range
          (Syntax_error.unclosed ~opening:(Lexer.spelling reader.tokens.(opener)) ~expected:(Syntax_error.quoted closing)
             ~found:(if stop < reader.count then Some reader.tokens.(stop) else None))
    | Unexpected index -> reject reader.tokens.(index).range (Syntax_error.unexpected (Lexer.spelling reader.tokens.(index)))) in
  (match !absorbed with
   | Some (next, proof :: _) when !proof_depth > 0 ->
       reader.unclosed_proof <- Some (reader.tokens.(proof).range, reader.tokens.(next).range);
       index := next
   | _ -> ());
  (match !index = reader.count, reader.lexical_error with
   | true, Some diagnostic -> raise (Rejected diagnostic)
   | _ -> ());
  (* No command begins with a command word and a colon, so one that ends
     this command there is a reserved word written as a name or label,
     as in [assumes inductive: P], and the command cannot be blamed for
     the proof it appears to lack. [quotient] and
     [structure] are command words only in their declaration forms, so
     they never end a command there and remain usable as labels. *)
  let next = significant reader !index in
  if next > first && next < reader.count && word reader (next + 1) ":" then
    reject reader.tokens.(next).range (Keywords.misuse (Lexer.spelling reader.tokens.(next)) "be used as a name or label");
  !index

let span reader first last =
  if first >= last then reject (if first = reader.count then reader.eof else reader.tokens.(first).range) "expected command content";
  Source.range reader.source reader.tokens.(first).range.start reader.tokens.(last - 1).range.stop

(* A grade bound is a world's name, which may contain plus signs, as
   [C+Dc] does. *)
let grade_world reader first last =
  if first = last then reject (if first = reader.count then reader.eof else reader.tokens.(first).range) "expected a grade world";
  let tokens = Array.sub reader.tokens first (last - first) |> Array.to_list in
  List.iter (fun (token : Lexer.token) ->
      if Lexer.is_documentation token.kind then
        reject token.range "documentation within a grade bound documents nothing") tokens;
  let label = String.concat "" (List.map Lexer.spelling tokens) in
  match World_name.of_name label with
  | Some world -> world
  | None -> reject (span reader first last) ("unknown grade world " ^ label)

(* A locale may have classed types absent from all explicit term
   parameters. Named type arguments determine these without introducing
   an artificial term witness or guessing from caller variable names. *)
let locale_types reader ~limit =
  if not (word reader reader.cursor "[" && word reader (reader.cursor + 1) "types") then []
  else (
    reader.cursor <- reader.cursor + 2;
    let rec bindings seen =
      let parameter, range =
        let written (token : Lexer.token) =
          let text = match Lexer.name_text token.kind with
            | Some _ as name -> name
            | None -> Lexer.type_variable_text token.kind in
          Option.map (fun name -> name, token.range) text in
        match Option.bind (current reader) written with
        | Some parameter -> advance reader; parameter
        | None -> wanted reader "a locale type parameter" in
      if List.exists (fun (name, _) -> String.equal name parameter) seen then
        reject range ("duplicate locale type argument " ^ parameter);
      expect reader "=";
      let first = reader.cursor in
      let spelling index = if index < limit then Some (Lexer.spelling reader.tokens.(index)) else None in
      (match Fragment.scan ~cancelled:reader.cancelled ~squares:true ~constructs:false ~spelling
          ~stop:(fun ~arms:_ index -> word reader index "," || word reader index "]") first with
       | Stopped next -> reader.cursor <- next
       | Unclosed {opener; closing; stop} ->
           reject reader.tokens.(opener).range (Syntax_error.unclosed ~opening:(Lexer.spelling reader.tokens.(opener))
             ~expected:(Syntax_error.quoted closing) ~found:(if stop < reader.count then Some reader.tokens.(stop) else None))
       | Unexpected index -> reject reader.tokens.(index).range (Syntax_error.unexpected (Lexer.spelling reader.tokens.(index))));
      if reader.cursor = first then wanted reader "a type after “=”";
      let seen = (parameter, span reader first reader.cursor) :: seen in
      if word reader reader.cursor "," then (advance reader; bindings seen)
      else (expect reader "]"; List.rev seen) in
    bindings [])

let locale_arguments reader ~limit ~stops =
  let arguments = ref [] in
  while reader.cursor < limit && not (List.exists (word reader reader.cursor) stops) do
    let first = reader.cursor in
    if word reader reader.cursor "(" then (
      (* A parenthesised argument pairs its brackets as a term does. *)
      let spelling index = if index < limit then Some (Lexer.spelling reader.tokens.(index)) else None in
      match Fragment.scan ~cancelled:reader.cancelled ~constructs:false ~spelling ~stop:(fun ~arms:_ index -> index > first) first with
      | Stopped next -> reader.cursor <- next
      | Unclosed {opener; closing; stop} ->
          reject reader.tokens.(opener).range (Syntax_error.unclosed ~opening:(Lexer.spelling reader.tokens.(opener))
            ~expected:(Syntax_error.quoted closing) ~found:(if stop < reader.count then Some reader.tokens.(stop) else None))
      | Unexpected index -> reject reader.tokens.(index).range (Syntax_error.unexpected (Lexer.spelling reader.tokens.(index))))
    else ignore (read_name reader);
    arguments := span reader first reader.cursor :: !arguments
  done;
  List.rev !arguments

(* A bound is [(at grade …)], diagnosed as one from its reserved words
   onwards; any other parenthesis, such as an instance's constraint list
   [(eq α, eq β) ⇒ …], belongs to the command. *)
let lemma_bound reader =
  if not (word reader reader.cursor "(" && (word reader (reader.cursor + 1) "at" || word reader (reader.cursor + 1) "grade")) then None
  else (
    let site = reader.cursor in
    expect reader "(";
    expect reader "at";
    expect reader "grade";
    let first = reader.cursor in
    while reader.cursor < reader.count && not (word reader reader.cursor ")") do
      if word reader reader.cursor ":" || is_command reader reader.cursor then
        wanted reader "“)” after the grade world";
      advance reader
    done;
    let last = reader.cursor in
    expect reader ")";
    Some {world = grade_world reader first last; site = span reader site reader.cursor})

let local_path theory path = Ident.make (List.hd theory.namespace_paths @ Ident.components path)

let enter_path theory path =
  let path = local_path theory path in
  theory.local_namespaces <- path :: theory.local_namespaces;
  theory.namespace_paths <- Ident.components path :: theory.namespace_paths

let fail reader theory diagnostic =
  if Option.is_none theory.failed_prefix then theory.failed_prefix <- Some (snapshot reader theory);
  theory.failures <- earliest reader diagnostic :: theory.failures

(* Where to read again after a command that starts at [start] failed:
   where the command ends by the layout of its proofs, or failing that
   at the next command keyword. *)
let resume reader start =
  let start = significant reader start in
  if start >= reader.count then reader.count else
  match boundary reader (start + 1) with
  | next -> next
  | exception Rejected _ ->
      let next = ref (start + 1) in
      while !next < reader.count && not (is_command reader !next) do incr next done;
      !next

let emit reader theory leading node =
  theory.commands_read <-
    {node; range = span reader leading.first reader.cursor; documentation = leading.documentation;
     pragmas = leading.pragmas} :: theory.commands_read

let read_heading reader theory leading keyword =
  advance reader;
  let title = if reader.cursor = reader.count then wanted reader "a heading title on the same line"
    else match Lexer.heading_title_text reader.tokens.(reader.cursor).kind with
      | Some title when title <> "" -> advance reader; title
      | Some _ | None -> wanted reader "a heading title on the same line" in
  let level = match keyword with
    | "section" -> Section | "subsection" -> Subsection | _ -> Subsubsection in
  emit reader theory leading (Heading (level, title))

let read_end reader theory leading =
  advance reader;
  (match theory.namespaces with
   | _ :: rest -> theory.namespaces <- rest; theory.namespace_paths <- List.tl theory.namespace_paths; emit reader theory leading (Scope Command.End)
   | [] -> reject (span reader leading.first reader.cursor) "end has no open scope")

let read_import reader theory leading =
  if theory.namespaces <> [] then reject (here reader) "imports belong at theory scope";
  (match leading.pragmas with
   | pragma :: _ -> reject pragma.range "This pragma allows nothing: an import declares nothing."
   | [] -> ());
  let opened = word reader reader.cursor "open" in
  if opened then advance reader;
  expect reader "import";
  let path, range = read_name reader in
  ignore (namespace_name "import" (path, range));
  let local = List.mem path theory.local_namespaces in
  if not local && not leading.in_header then
    reject range ("import of " ^ Ident.to_string path
                  ^ " after the theory's first command; imports belong in its header, before any other command");
  if not local && Hashtbl.mem theory.imported (Ident.to_string path) then
    reject range ("duplicate import " ^ Ident.to_string path);
  let alias = if word reader reader.cursor "as" then (
      advance reader;
      let local, range = read_name reader in
      ignore (namespace_name "import alias" (local, range));
      if List.length (Ident.components local) <> 1 then reject range "an alias must have one component";
      Some (Ident.basename local)) else None in
  let public = word reader reader.cursor "public" in
  if public then (
    if local then reject (here reader) "only an imported theory can be re-exported; this namespace belongs to this theory";
    advance reader);
  if not local then (
    Hashtbl.add theory.imported (Ident.to_string path) ();
    theory.imports_read <- {path = Theory_name.of_ident path; site = range; public} :: theory.imports_read);
  if local && not opened && Option.is_none alias then
    reject range ("import of " ^ Ident.to_string path
                  ^ ", a namespace of this theory, does nothing; open it or give it an alias");
  if opened || public || Option.is_some alias then emit reader theory leading (Import {path; alias; opened; public})
  else Option.iter (fun block -> reject (Documentation.span block)
      "Document the imported theory rather than its import declaration.") leading.documentation

let read_scope reader theory leading keyword =
  advance reader;
  let path, range = read_name reader in
  (* A block may open a type's lowercase namespace, which only its
     last component can be; the theory checks the type exists. *)
  (match keyword, List.rev (Ident.components path) with
   | "namespace", _ :: (_ :: _ as enclosing) -> ignore (namespace_name keyword (Ident.make (List.rev enclosing), range))
   | "namespace", _ -> ()
   | _ -> ignore (namespace_name keyword (path, range)));
  if keyword = "namespace" then (
    expect reader "where";
    enter_path theory path;
    theory.namespaces <- ("namespace " ^ Ident.to_string path, range) :: theory.namespaces;
    emit reader theory leading (Scope (Command.Namespace path)))
  else emit reader theory leading (Scope (Command.Open path))

let read_hide reader theory leading =
  advance reader;
  let pattern=word reader reader.cursor "pattern" in
  if pattern then advance reader else expect reader "notation";
  let name, _ = read_name reader in
  emit reader theory leading (Scope (if pattern then Command.Hide_pattern name else Command.Hide name))

let read_corecursive_function reader theory leading =
  advance reader;
  let bound = lemma_bound reader in
  let last = boundary reader reader.cursor in
  let productivity = ref reader.cursor in
  while !productivity < last && not (word reader !productivity "productivity") do incr productivity done;
  if !productivity = last then (
    if Option.is_some bound then reject (span reader leading.first last) "a corecursive grade bound requires a productivity proof";
    reader.cursor <- last;
    emit reader theory leading (Declaration (Function, span reader leading.first last)))
  else (
    let declaration = span reader leading.first !productivity in
    reader.cursor <- !productivity + 1;
    if word reader reader.cursor "relation" then reject (here reader) "supply a unique-solution productivity proof here";
    let proof = match Proof_text.parse ~cancelled:reader.cancelled (span reader reader.cursor last) with
      | Ok proof -> proof | Error diagnostic -> raise (Rejected diagnostic) in
    reader.cursor <- last;
    emit reader theory leading (Corecursive_function {declaration;attributes=[];bound;proof}))

let read_partial_function reader theory leading =
  let last = boundary reader (reader.cursor + 2) in
  let termination = ref (reader.cursor + 2) in
  while !termination < last && not (word reader !termination "termination") do incr termination done;
  reader.cursor <- last;
  if !termination < last then
    reject (span reader !termination last) "a partial function needs no termination proof; define it with fun to prove one";
  emit reader theory leading (Declaration (Function, span reader leading.first last))

let read_function reader theory leading =
  advance reader;
  let bound = lemma_bound reader in
  let last = boundary reader reader.cursor in
  let termination = ref reader.cursor in
  while !termination < last && not (word reader !termination "termination") do incr termination done;
  if !termination = last then (
    if Option.is_some bound then reject (span reader leading.first last) "a function grade bound requires a termination proof";
    reader.cursor <- last;
    emit reader theory leading (Declaration (Function, span reader leading.first last)))
  else (
    let declaration = span reader leading.first !termination in
    reader.cursor <- !termination + 1;
    if not (word reader reader.cursor "relation") then wanted reader "“relation” after “termination”";
    advance reader;
    let relation_first = reader.cursor in
    while reader.cursor < last && not (word reader reader.cursor "by" || word reader reader.cursor "proof" || word reader reader.cursor "using") do advance reader done;
    if reader.cursor = last then reject (span reader leading.first last) "termination requires by or proof";
    if reader.cursor = relation_first then wanted reader "a termination relation";
    let relation = span reader relation_first reader.cursor in
    let incomplete = ref None in
    let parsed = Proof_text.parse ~cancelled:reader.cancelled ~on_failure:(fun proof -> incomplete := Some proof) (span reader reader.cursor last)
      |> Result.map_error (explain_unclosed reader) in
    let proof = match parsed with
      | Ok proof -> proof
      | Error diagnostic ->
          (match !incomplete with Some proof -> proof | None -> raise (Rejected diagnostic)) in
    reader.cursor <- last;
    emit reader theory leading (Recursive_function {declaration; relation; bound; proof});
    match parsed with Ok _ -> () | Error diagnostic -> raise (Rejected diagnostic))

(* A [deriving] request at a comprehension type proves its
   invariance, so its declaration runs to its [by] or [proof]. *)
let read_proved_deriving reader theory leading =
  advance reader;
  let last = boundary reader reader.cursor in
  let by = ref reader.cursor in
  while !by < last && not (word reader !by "by" || word reader !by "proof") do incr by done;
  let declaration = span reader leading.first !by in
  let proof = match Proof_text.parse ~cancelled:reader.cancelled (span reader !by last) with
    | Ok proof -> proof
    | Error diagnostic -> raise (Rejected (explain_unclosed reader diagnostic)) in
  reader.cursor <- last;
  emit reader theory leading (Proved_deriving {declaration; bound = None; proof})

let read_declaration reader theory leading keyword =
  advance reader;
  if keyword = "notation" && word reader reader.cursor "type" then advance reader;
  let last = boundary reader reader.cursor in
  if last = reader.cursor then wanted reader "a declaration after the keyword";
  reader.cursor <- last;
  let kind = match keyword with
    | "data" -> Data | "codata" -> Codata | "structure" -> Structure | "class" -> Class | "type" -> Type | "def" -> Definition | "inductive" -> Inductive | "coinductive" -> Coinductive | "declare" -> Attributes | "include" -> Include
    | "pattern" -> Pattern | "alias" -> Alias | "native_mapping" -> Native_mapping
    | "derivation" -> Derivation | "deriving" -> Deriving | "reflection" -> Reflection | "register" -> Registration
    | "ruleset" -> Rule_set
    | _ -> Notation in
  emit reader theory leading (Declaration (kind, span reader leading.first last))

let read_lemmas reader theory leading =
  advance reader;
  let name, _ = introduced reader "name a collection of facts" in
  let attributes = read_attributes reader in
  expect reader "=";
  let last = boundary reader reader.cursor in
  let facts = span reader reader.cursor last in
  reader.cursor <- last;
  emit reader theory leading (Lemmas {name; attributes; facts})

let read_notepad reader theory leading =
  advance reader;
  if not (word reader reader.cursor "proof") then wanted reader "“proof” after “notepad”";
  let last = boundary reader reader.cursor in
  let incomplete = ref None in
  let parsed = Proof_text.parse ~cancelled:reader.cancelled ~on_failure:(fun proof -> incomplete := Some proof) (span reader reader.cursor last)
    |> Result.map_error (explain_unclosed reader) in
  let proof = match parsed with
    | Ok proof -> proof
    | Error diagnostic -> (match !incomplete with Some proof -> proof | None -> raise (Rejected diagnostic)) in
  reader.cursor <- last;
  emit reader theory leading (Notepad proof);
  (match parsed with Ok _ -> () | Error diagnostic -> raise (Rejected diagnostic))

let read_bundle reader theory leading =
  advance reader;
  let name, _ = introduced reader "name a bundle" in
  expect reader "where";
  let declarations = ref [] in
  while reader.cursor < reader.count && not (word reader reader.cursor "end") do
    if is_documentation reader reader.cursor then
      reject reader.tokens.(reader.cursor).range "Document the bundle rather than its declarations; documentation here documents nothing.";
    if is_pragma reader reader.cursor then
      reject reader.tokens.(reader.cursor).range "Write the pragma before the bundle; within its body a pragma allows nothing.";
    let first = reader.cursor in
    let keyword = Lexer.spelling reader.tokens.(reader.cursor) in
    if not (List.mem keyword ["declare"; "notation"; "syntax"; "include"]) then
      reject (here reader) "a bundle may contain declare, notation, syntax, or include commands";
    advance reader;
    if keyword = "notation" && word reader reader.cursor "type" then advance reader;
    let last = boundary reader reader.cursor in
    if last = reader.cursor then wanted reader "bundle declaration content";
    reader.cursor <- last;
    declarations := span reader first last :: !declarations
  done;
  expect reader "end";
  if !declarations = [] then reject (span reader leading.first reader.cursor) "a bundle must contain at least one declaration";
  emit reader theory leading (Bundle {name; declarations = List.rev !declarations})

let read_locale reader theory leading =
  advance reader;
  let name, range = read_name reader in
  ignore (namespace_name "locale" (name, range));
  expect reader "=";
  let start = reader.cursor in
  let last = boundary reader start in
  let opening = last > start && word reader (last - 1) "where" in
  let stop = if opening then last - 1 else last in
  let rec parents acc =
    if reader.cursor = stop || word reader reader.cursor "fixes" || word reader reader.cursor "assumes" then List.rev acc else (
      let first = reader.cursor in
      let written, _ = read_name reader in
      let prefix, locale, labelled = if word reader reader.cursor ":" then (
          advance reader; let locale, _ = read_name reader in written, locale, true)
        else Ident.of_string (Ident.basename written), written, false in
      let type_arguments = locale_types reader ~limit:stop in
      let arguments = locale_arguments reader ~limit:stop ~stops:["+"; "fixes"; "assumes"] in
      let parent = {prefix; labelled; locale; type_arguments; arguments; range = span reader first reader.cursor} in
      if reader.cursor < stop then (
        let plus = reader.tokens.(reader.cursor).range in
        expect reader "+";
        (* A [+] continues the command onto the next line, so a
           command word after it was absorbed rather than ending it. *)
        let command_follows () =
          Option.fold ~none:false ~some:Keywords.is_command (name_at reader reader.cursor) in
        if reader.cursor = stop || command_follows () then
          reject plus "expected a parent locale, “fixes” or “assumes” after “+”";
        parents (parent :: acc))
      else List.rev (parent :: acc)) in
  let parents = parents [] in
  let context = if reader.cursor = stop then Source.range reader.source (here reader).start (here reader).start else span reader reader.cursor stop in
  reader.cursor <- last;
  if opening then (enter_path theory name; theory.namespaces <- ("locale " ^ Ident.to_string name, range) :: theory.namespaces);
  emit reader theory leading (Locale {name; parents; context; opening})

let read_context_block reader theory leading =
  let opening = reader.tokens.(reader.cursor).range in
  reader.cursor <- reader.cursor + 2;
  let rec bundles acc =
    if reader.cursor >= reader.count then wanted reader "“where” after the bundles"
    else if word reader reader.cursor "where" then List.rev acc
    else bundles (fst (read_name reader) :: acc) in
  let names = bundles [] in
  if names = [] then reject (here reader) "context includes names at least one bundle";
  expect reader "where";
  (* The scope names nothing: declarations inside stay where they were. *)
  theory.namespace_paths <- List.hd theory.namespace_paths :: theory.namespace_paths;
  theory.namespaces <- ("context includes", opening) :: theory.namespaces;
  emit reader theory leading (Scope (Command.Include_scope names))

let read_context reader theory leading =
  advance reader; let name, range = introduced reader "name a context" in
  expect reader "where";
  enter_path theory name;
  theory.namespaces <- ("context " ^ Ident.to_string name, range) :: theory.namespaces;
  emit reader theory leading (Context name)

let read_interpretation reader theory leading keyword =
  advance reader;
  let bound = lemma_bound reader in
  let prefix, _ = introduced reader "prefix an interpretation" in expect reader ":";
  let locale, _ = read_name reader in
  (* The arguments end at the proof, and the proof within this command:
     without one, the next command's words are not arguments. *)
  let last = boundary reader reader.cursor in
  let type_arguments = locale_types reader ~limit:last in
  let arguments = locale_arguments reader ~limit:last ~stops:["for"; "by"; "proof"; "using"] in
  let classes = if reader.cursor < last && word reader reader.cursor "for" then (
      advance reader;
      let start = reader.cursor in
      while reader.cursor < last && not (List.exists (word reader reader.cursor) ["by"; "proof"; "using"]) do advance reader done;
      if reader.cursor = start then wanted reader "the class constraints after “for”";
      Some (span reader start reader.cursor))
    else None in
  if reader.cursor = last then
    reject (span reader leading.first last) ((if keyword = "sublocale" then "a sublocale" else "an interpretation")
                              ^ " requires by or proof");
  let proof = match Proof_text.parse ~cancelled:reader.cancelled (span reader reader.cursor last) with
    | Ok proof -> proof | Error diagnostic -> raise (Rejected (explain_unclosed reader diagnostic)) in
  reader.cursor <- last;
  if keyword = "sublocale" && Option.is_some classes then
    reject (span reader leading.first last) "a sublocale takes its classes from its locale; constrain them there";
  emit reader theory leading (Interpretation {prefix; locale; type_arguments; arguments; classes; bound; proof; sublocale = keyword = "sublocale"})

let read_ml reader theory leading =
  advance reader;
  let name = namespace_name "ML module" (read_name reader) in
  theory.local_namespaces <- local_path theory name :: theory.local_namespaces;
  expect reader ":";
  let interface = ml_block reader in
  expect reader "=";
  let implementation = ml_block reader in
  emit reader theory leading (ML {name; interface; implementation})

let read_method reader theory leading =
  advance reader;
  let name, _ = introduced reader "name a method" in
  expect reader "=";
  let body = reader.cursor in
  let last = boundary reader body in
  if last = body then wanted reader "an OCaml module and exported value, or a script of methods";
  (* A bare qualified name, [Module.value], is an OCaml method; any
     other body is a script of existing methods. *)
  let bare = match read_name reader with
    | implementation, _ when reader.cursor = last && List.length (Ident.components implementation) >= 2 -> Some implementation
    | _ | exception Rejected _ -> None in
  (match bare with
   | Some implementation -> emit reader theory leading (Method {name; implementation})
   | None ->
       reader.cursor <- body;
       let script = match Proof_script.parse ~cancelled:reader.cancelled (span reader body last) with
         | Ok script -> script
         | Error diagnostic -> raise (Rejected diagnostic) in
       reader.cursor <- last;
       emit reader theory leading (Macro {name; script}))

(* An instance names nothing and states nothing: the declaration runs to
   its [by], and the obligation is computed from the class afterwards. *)
let read_instance reader theory leading =
  advance reader;
  let bound = lemma_bound reader in
  let header_end = boundary reader reader.cursor in
  let member_start = significant reader header_end in
  let local = header_end > reader.cursor && word reader (header_end - 1) "where"
      && (word reader member_start "def" || word reader member_start "fun") in
  let definitions = ref [] in
  let declaration = if local then (
      if header_end = reader.cursor || not (word reader (header_end - 1) "where") then
        reject (here reader) "instance definitions require where";
      let declaration = span reader leading.first (header_end - 1) in
      reader.cursor <- header_end;
      let more = ref true in
      while !more do
        let documentation, pragmas = annotations reader in
        let member_first = reader.cursor in
        let kind = if word reader reader.cursor "def" then Definition
          else if word reader reader.cursor "fun" then Function
          else wanted reader "“def” or “fun” in the instance body" in
        advance reader;
        let last = boundary reader reader.cursor in
        let stop = ref reader.cursor in
        while !stop < last && not (List.exists (word reader !stop) ["by"; "proof"; "using"]) do incr stop done;
        let range = span reader member_first !stop in
        definitions := {node = Declaration (kind, range); range; documentation; pragmas} :: !definitions;
        reader.cursor <- !stop;
        more := !stop = last && (word reader (significant reader reader.cursor) "def" || word reader (significant reader reader.cursor) "fun")
      done;
      declaration)
    else (
      let by = ref reader.cursor in
      while !by < header_end && not (List.exists (word reader !by) ["by"; "proof"; "using"]) do incr by done;
      if !by <= leading.first || not (word reader (!by - 1) "where") then
        wanted reader "“where” followed by instance definitions or a proof";
      let declaration = span reader leading.first (!by - 1) in
      reader.cursor <- !by;
      declaration) in
  if not (List.exists (word reader reader.cursor) ["by"; "proof"; "using"]) then
    reject (here reader) "an instance requires by or proof";
  let last = boundary reader reader.cursor in
  let proof = match Proof_text.parse ~cancelled:reader.cancelled (span reader reader.cursor last) with
    | Ok proof -> proof
    | Error diagnostic -> raise (Rejected (explain_unclosed reader diagnostic)) in
  reader.cursor <- last;
  emit reader theory leading (Instance {declaration; definitions = List.rev !definitions; bound; proof})

(* A quotient's obligation is computed from its relation, as an
   instance's is from its class, so the declaration runs to its [by]. *)
let read_quotient reader theory leading =
  advance reader;
  let bound = lemma_bound reader in
  let last = boundary reader reader.cursor in
  let by = ref reader.cursor in
  while !by < last && not (word reader !by "by" || word reader !by "proof" || word reader !by "using") do incr by done;
  if !by = last then reject (span reader leading.first last) "a quotient requires by or proof";
  let declaration = span reader leading.first !by in
  let proof = match Proof_text.parse ~cancelled:reader.cancelled (span reader !by last) with
    | Ok proof -> proof
    | Error diagnostic -> raise (Rejected (explain_unclosed reader diagnostic)) in
  reader.cursor <- last;
  emit reader theory leading (Quotient {declaration; bound; proof})

let read_statement reader theory leading keyword =
  advance reader;
  let statement_role = List.find_map (fun (role, spelling) -> if spelling = keyword then Some role else None) roles in
  let lemma_grade = if Option.is_some statement_role then lemma_bound reader else None in
  let name, _ = introduced reader (if Option.is_some statement_role then "name a " ^ keyword else "name a specification") in
  let attributes = read_attributes reader in
  expect reader ":";
  (* The clauses themselves are the parser's, but the splitter still
     checks that one opens the statement: that is what tells a lemma
     whose [shows] was forgotten from a lemma whose proof is missing,
     and it does so before any mathematics is read. *)
  if Option.is_some statement_role && not (List.exists (word reader reader.cursor) ["fixes"; "assumes"; "shows"; "obtains"]) then
    wanted reader "“fixes”, “assumes”, “shows” or “obtains”";
  let statement_first = reader.cursor in
  let last = boundary reader reader.cursor in
  let by = ref statement_first in
  while !by < last && not (word reader !by "by" || word reader !by "proof" || word reader !by "using") do incr by done;
  if !by = last then reject (span reader leading.first last) ("a " ^ keyword ^ " requires by or proof");
  (* [by], [proof] and the reserved [using] end the statement, which
     must already have said what it shows. *)
  if Option.is_some statement_role && not (List.exists (fun index -> word reader index "shows" || word reader index "obtains")
                                 (List.init (!by - statement_first) (( + ) statement_first))) then
    reject reader.tokens.(!by).range (Printf.sprintf
      "expected “shows” or “obtains” before “%s”, a reserved word that ends the statement"
      (Lexer.spelling reader.tokens.(!by)));
  let grade = ref statement_first in
  while !grade < !by && not (word reader !grade "grade") do incr grade done;
  let bound =
    if Option.is_some statement_role then (
      if !grade <> !by then reject reader.tokens.(!grade).range
          (Printf.sprintf "place the grade bound after “%s”: %s (at grade I) name: shows …" keyword keyword);
      lemma_grade)
    else if !grade = !by then None
    else Some {world = grade_world reader (!grade + 1) !by; site = span reader !grade !by} in
  let statement = span reader statement_first !grade in
  let proof_range = span reader !by last in
  let incomplete = ref None in
  let parsed = Proof_text.parse ~cancelled:reader.cancelled ~on_failure:(fun proof -> incomplete := Some proof) proof_range
    |> Result.map_error (explain_unclosed reader) in
  let proof = match parsed with
    | Ok proof -> proof
    | Error diagnostic -> (match !incomplete with Some proof -> proof | None -> raise (Rejected diagnostic)) in
  reader.cursor <- last;
  (match statement_role with
   | Some role -> emit reader theory leading (Lemma {role; name; attributes; statement; bound; proof})
   | None -> emit reader theory leading (Specification {declaration = span reader leading.first !grade; attributes; bound; proof}));
  (match parsed with Ok _ -> () | Error diagnostic -> raise (Rejected diagnostic))

(** Read one command, or report what is wrong with it and find where to read
    again. *)
let read_command reader theory =
  let start = reader.cursor in
  try
    let documentation, pragmas = annotations reader in
    if reader.cursor = reader.count then (
      match documentation, pragmas with
      | Some block, _ -> reject (Documentation.span block) "This documentation comment documents nothing; it precedes the end of the theory."
      | None, pragma :: _ -> reject pragma.range "This pragma allows nothing; it precedes the end of the theory."
      | None, [] -> ());
    let first = reader.cursor in
    let importing = word reader reader.cursor "import" || (word reader reader.cursor "open" && word reader (reader.cursor + 1) "import") in
    let in_header = theory.header in
    if not importing then theory.header <- false;
    let leading = {first; documentation; pragmas; in_header} in
    match Lexer.name_text reader.tokens.(reader.cursor).kind with
    | Some ("section" | "subsection" | "subsubsection" as keyword) -> read_heading reader theory leading keyword
    | Some "end" -> read_end reader theory leading
    | Some "import" | Some "open" when word reader reader.cursor "import" || word reader (reader.cursor + 1) "import" -> read_import reader theory leading
    | Some ("open" | "namespace" as keyword) -> read_scope reader theory leading keyword
    | Some "hide" -> read_hide reader theory leading
    | Some "cofun" -> read_corecursive_function reader theory leading
    | Some "partial" when word reader (reader.cursor + 1) "fun" -> read_partial_function reader theory leading
    | Some "fun" -> read_function reader theory leading
    | Some "include" when theory.namespaces = [] ->
        reject (here reader) "a theory-level include never ends; scope the bundle with context includes B where … end"
    | Some "deriving" when
        (let last = boundary reader (reader.cursor + 1) in
         let rec proved index = index < last && (word reader index "by" || word reader index "proof" || proved (index + 1)) in
         proved (reader.cursor + 1)) -> read_proved_deriving reader theory leading
    | Some ("data" | "codata" | "native_mapping" | "structure" | "class" | "type" | "def" | "inductive" | "coinductive" | "notation" | "syntax" | "declare" | "include"
                 | "pattern" | "alias" | "derivation" | "deriving" | "reflection" | "register" | "ruleset" as keyword) ->
        read_declaration reader theory leading keyword
    | Some "lemmas" -> read_lemmas reader theory leading
    | Some "notepad" -> read_notepad reader theory leading
    | Some "bundle" -> read_bundle reader theory leading
    | Some "locale" -> read_locale reader theory leading
    | Some "context" when word reader (reader.cursor + 1) "includes" -> read_context_block reader theory leading
    | Some "context" -> read_context reader theory leading
    | Some ("interpretation" | "sublocale" as keyword) -> read_interpretation reader theory leading keyword
    | Some "ML" -> read_ml reader theory leading
    | Some "method" -> read_method reader theory leading
    | Some "instance" -> read_instance reader theory leading
    | Some "quotient" -> read_quotient reader theory leading
    | Some keyword when keyword = "specification" || Keywords.is_statement keyword -> read_statement reader theory leading keyword
    | _ -> wanted reader "a theory command"
  with Rejected diagnostic ->
    fail reader theory diagnostic;
    reader.cursor <- max reader.cursor (resume reader start)

(* A theory link's code label contains this prefix literally. Most sources
   contain none, so keep the cheap guard before analysing their comments. *)
let has_theory_links source =
  let text = Source.text source and prefix = Documentation.kind_name Theory ^ "@" in
  let length = String.length text and width = String.length prefix in
  let rec agrees start offset =
    offset = width || (text.[start + offset] = prefix.[offset] && agrees start (offset + 1)) in
  let rec from index =
    match String.index_from_opt text index prefix.[0] with
    | None -> false
    | Some start -> start + width <= length && (agrees start 1 || from (start + 1)) in
  from 0

let parse_uncached ?(cancelled = fun () -> false) ?on_failure source =
  Callback_guard.protect cancelled @@ fun cancelled ->
  let lexical_error = ref None in
  let prefix = ref [||] in
  let tokens =
    try Lexer.scan_theory ~cancelled ~on_failure:(fun tokens -> prefix := tokens) (Source.whole source)
    with Lexer.Error diagnostic -> lexical_error := Some diagnostic; !prefix in
  let link document =
    if has_theory_links source then {document with theory_links = Documentation.theory_links tokens}
    else document in
  let end_of_text = String.length (Source.text source) in
  let reader = {
    source; cancelled; tokens;
    count = Array.length tokens;
    cursor = 0;
    eof = Source.range source end_of_text end_of_text;
    lexical_error = !lexical_error;
    unclosed_proof = None;
  } in
  try
    let documentation, pragmas = annotations reader in
    expect reader "theory";
    let name = namespace_name "theory" (read_name reader) in
    expect reader "where";
    let theory = {
      theory_name = name;
      theory_documentation = documentation;
      theory_pragmas = pragmas;
      imports_read = [];
      imported = Hashtbl.create 32;
      namespaces = [];
      namespace_paths = [Ident.components name];
      local_namespaces = [];
      commands_read = [];
      header = true;
      failures = [];
      failed_prefix = None;
    } in
    while reader.cursor < reader.count do read_command reader theory done;
    Option.iter (fail reader theory) reader.lexical_error;
    (match theory.namespaces with
     | (scope, range) :: _ ->
         fail reader theory (Diagnostic.error ~code:Diagnostic.Theory_syntax ~phase:Diagnostic.Parsing range
                               (scope ^ " is not closed; expected end before the end of the theory"))
     | [] -> ());
    (* A lexical error stands for every error a command it truncated ran
       into, and is reported once. *)
    let key (diagnostic : Diagnostic.t) = diagnostic.primary.start, diagnostic.primary.stop, diagnostic.code, diagnostic.message in
    let seen = Hashtbl.create (List.length theory.failures) in
    let failures = List.rev theory.failures
      |> List.filter (fun diagnostic ->
          let key = key diagnostic in
          if Hashtbl.mem seen key then false else (Hashtbl.add seen key (); true))
      |> List.stable_sort (fun (left : Diagnostic.t) (right : Diagnostic.t) -> Int.compare left.primary.start right.primary.start) in
    match failures with
    | [] -> Ok (link (snapshot reader theory))
    | first :: further ->
        Option.iter (fun report -> Option.iter (fun prefix -> report (link prefix)) theory.failed_prefix) on_failure;
        Error (first, further)
  with Rejected diagnostic -> Error (earliest reader diagnostic, [])


(* The header alone, from the tokens of a prefix of the source, doubling the
   prefix until the header ends within it. A token is taken as the whole
   source would lex it only when another token follows it in the prefix, and
   whether a command is an import is decided by its first two tokens, so the
   header is accepted only once the first command after the imports has two
   tokens after its first; anything that fails within a prefix shorter than
   the source is read again from a longer one. *)
let parse_header source =
  let text = Source.text source and linked = has_theory_links source in
  let length = String.length text in
  (* A prefix ends before a character, not within one. *)
  let rec boundary stop = if stop < length && Char.code text.[stop] land 0xc0 = 0x80 then boundary (stop - 1) else stop in
  let rec attempt limit =
    let complete = limit >= length in
    let prefix = ref [||] and failed = ref false in
    let tokens =
      try Lexer.scan_theory ~on_failure:(fun tokens -> prefix := tokens) (Source.range source 0 (boundary (min limit length)))
      with Lexer.Error _ -> failed := true; !prefix in
    let reader = {source; cancelled = (fun () -> false); tokens; count = Array.length tokens; cursor = 0;
                  eof = Source.range source length length; lexical_error = None; unclosed_proof = None} in
    let importing index = word reader index "import" || (word reader index "open" && word reader (index + 1) "import") in
    let header =
      try
        let documentation, pragmas = annotations reader in
        expect reader "theory";
        let name = namespace_name "theory" (read_name reader) in
        expect reader "where";
        let theory = {
          theory_name = name; theory_documentation = documentation; theory_pragmas = pragmas; imports_read = [];
          imported = Hashtbl.create 32; namespaces = []; namespace_paths = [Ident.components name];
          local_namespaces = []; commands_read = []; header = true; failures = []; failed_prefix = None;
        } in
        let rec imports () =
          let next = significant reader reader.cursor in
          if next >= reader.count then complete
          else if importing next then (read_command reader theory; imports ())
          else complete || next + 2 < reader.count in
        if imports () && theory.failures = [] && not (complete && !failed) then
          let document = snapshot reader theory in
          Some (if linked then {document with theory_links = Documentation.theory_links tokens} else document)
        else None
      with Rejected _ -> None in
    match header with
    | Some _ -> header
    | None -> if complete then None else attempt (2 * limit) in
  (* The links a theory's documentation writes are found among all of its
     tokens, so a source writing one is lexed whole. *)
  attempt (if linked then length else 4096)

(* Concurrent loads share immutable parses of the exact same source, for as
   long as one of them holds its parse: the cell holds the parse weakly, so
   that a parse every reader has released is collected although its source
   lives on, as it does in the provenance of every theory checked from it.
   Incomplete parses still run their recovery callback. *)
type parse_cell = {
  key : Source.t Weak.t;
  lock : Mutex.t;
  value : t Weak.t;
}

let parse_lock = Mutex.create ()
let parses : (int, parse_cell) Hashtbl.t = Hashtbl.create 256
let parse_insertions = ref 0

let parse ?(cancelled = fun () -> false) ?on_failure source =
  if cancelled () then raise Control_exception.Cancelled;
  let cell = Mutex.protect parse_lock (fun () ->
      let identity = Source.identity source in
      match Hashtbl.find_opt parses identity with
      | Some cell -> cell
      | None ->
          incr parse_insertions;
          (* Weak keys themselves occupy allocation pools. Prune dead cells
             regularly, rather than retaining tiny survivors from thousands
             of terminated request domains until the hard index cap. *)
          if !parse_insertions >= 64 || Hashtbl.length parses >= 16384 then (
            parse_insertions := 0;
            Hashtbl.filter_map_inplace (fun _ cell -> if Weak.check cell.key 0 then Some cell else None) parses;
            if Hashtbl.length parses >= 16384 then Hashtbl.reset parses);
          let key = Weak.create 1 in Weak.set key 0 (Some source);
          let cell = {key; lock = Mutex.create (); value = Weak.create 1} in
          Hashtbl.replace parses identity cell;
          cell) in
  let rec acquire () =
    if cancelled () then raise Control_exception.Cancelled;
    if not (Mutex.try_lock cell.lock) then (Unix.sleepf 0.001; acquire ()) in
  acquire ();
  Fun.protect ~finally:(fun () -> Mutex.unlock cell.lock) (fun () ->
      match Weak.get cell.value 0 with
      | Some document when document.source == source -> Ok document
      | Some _ | None ->
          match parse_uncached ~cancelled ?on_failure source with
          | Ok document as result -> Weak.set cell.value 0 (Some document); result
          | Error _ as result -> result)
