[@@@warning "+4"]

(** Outer-language keywords cannot be claimed as mathematical literals: the
    command parser must find boundaries before a theory's notation is known. *)
let statements = ["lemma"; "theorem"; "proposition"; "corollary"; "example"]

let commands = statements @ ["lemmas"; "notepad"; "bundle"; "include"; "data"; "codata"; "native_mapping"; "structure"; "type"; "def"; "fun"; "cofun"; "pattern"; "alias"; "inductive"; "coinductive"; "notation"; "syntax"; "declare"; "specification";
                "quotient"; "hide"; "derivation"; "deriving"; "reflection"; "register"; "ruleset";
                "class"; "instance"; "locale"; "context"; "interpretation"; "sublocale";
                "section"; "subsection"; "subsubsection"; "import"; "open"; "namespace"; "end"; "ML"; "method"]

(* A command word after a dot is a fact's member component, as [def] is in
   [declare twice.def [simp]]; after a plus it continues a world's name; after an equals sign it is
   the right-hand side, as [fun] is in [notation type arrow : … = fun]. *)
let continuing = ["."; "+"; "="]

let proof_steps = ["bundle"; "include"; "let"; "declare"; "notation"; "syntax"; "fix"; "assume"; "presume"; "have"; "show"; "apply"; "qed"; "note"; "from"; "then"; "with"; "hence"; "thus"; "obtain"; "consider"; "define"; "case"; "next"; "also"; "finally"; "moreover"; "ultimately"; "{"; "}"]

(* The words that divide a command or a step into its parts, wherever
   they stand in it outside brackets: a header from its body, a statement's
   clauses, a claim from its proof. *)
let separators = ["theory"; "where"; "by"; "at"; "grade"; "fixes"; "assumes"; "shows"; "obtains"; "and"; "if"; "for";
                  "proof"; "qed"; "using"; "via"; "satisfying"; "termination"; "productivity"]

(* The complete [reflection name : carrier by handler where {],
   [register handler where] and [ruleset name] headers, the last alone on
   its line, are unambiguous, so their first words remain ordinary
   mathematical names. *)
let reserved = List.filter (fun word -> not (List.mem word ["reflection"; "register"; "ruleset"])) commands
  @ List.filter (fun word -> word <> "{" && word <> "}") proof_steps @ separators

(* [let] is also a proof step; the step is always [let ?x = t], so a [let]
   followed by anything but [?] is the term construct [let x = t in u]. *)
let term_keywords = ["if"; "then"; "else"; "case"; "of"; "let"; "in"]

(* The command splitters ask these of nearly every token: by hashing, never
   by walking a list of strings. The tables are never changed, so any
   domain may read them. *)
module Words = Hashtbl.Make (String)

let member words =
  let table = Words.create (2 * List.length words) in
  List.iter (fun word -> Words.replace table word ()) words;
  Words.mem table

let is_command = member commands
let is_statement = member statements
let is_continuing = member continuing
let is_proof_step = member proof_steps
let is_reserved = member reserved
let is_term_keyword = member term_keywords
let is_separator = member separators

type bracket = Opens of string | Closes | Plain

(* Parentheses and braces pair in every notation, so they delimit terms for
   the outer syntax. Square brackets pair only where the outer syntax spells
   with them, and only outside parentheses and braces: notation may leave
   them unpaired, as the interval ]a, b[ does. *)
let bracket ?(squares = false) enclosing spelling =
  let outermost = match enclosing with [] | "]" :: _ -> true | _ -> false in
  match spelling with
  | "(" -> Opens ")"
  | "{" -> Opens "}"
  | ")" | "}" -> Closes
  | "[" when squares && outermost -> Opens "]"
  | "]" when squares && outermost -> Closes
  | _ -> Plain

let close enclosing spelling =
  let rec innermost = function
    | expected :: rest when expected = spelling -> Some rest
    | "]" :: rest when spelling <> "]" -> innermost rest
    | _ -> None in
  innermost enclosing

let construct_end word index =
  (* The index after [wanted] at this construct's depth, passing over nested
     constructs and brackets, and giving up at a closing bracket of the
     enclosing text or at a reserved word that could not be inside a term,
     such as the [using] before a fact transformation [f[of x]]. *)
  let rec seek i depth wanted =
    match word i with
    | None -> None
    | Some w when depth = 0 && w = wanted -> Some (i + 1)
    | Some w when bracket [] w <> Plain ->
        if bracket [] w = Closes then (if depth = 0 then None else seek (i + 1) (depth - 1) wanted)
        else seek (i + 1) (depth + 1) wanted
    | Some ("if" | "case" | "let") when depth = 0 ->
        (match construct i with Some j -> seek j depth wanted | None -> None)
    | Some w when depth = 0 && is_reserved w && not (is_term_keyword w) -> None
    | Some _ -> seek (i + 1) depth wanted
  and construct i = match word i with
    | Some "if" -> Option.bind (seek (i + 1) 0 "then") (fun j -> seek j 0 "else")
    | Some "case" -> seek (i + 1) 0 "of"
    | Some "let" when word (i + 1) <> Some "?" -> seek (i + 1) 0 "in"
    | _ -> None in
  construct index

(* The command words that begin a command only in their declaration form,
   which the command splitter tells by that form (see [Theory_syntax]): they
   are ordinary names wherever a name is followed by what a declaration is
   not. *)
let contextual = ["quotient"; "structure"; "derivation"; "reflection"; "register"; "pattern"; "ruleset"]

let is_contextual = member contextual

let reserved_label word = is_reserved word && not (is_contextual word)

let misuse word role = Syntax_error.quoted word ^ " is a reserved word and cannot " ^ role

let written_name (token : Lexer.token option) =
  Option.bind token (fun (token : Lexer.token) -> Lexer.name_text token.kind)

let local_name token = match written_name token with
  | Some name when String.contains name '.' ->
      Error (Syntax_error.expected ~expected:"a simple local name" ~found:token)
  | Some name when is_reserved name -> Error (misuse name "be a local name")
  | Some name -> Ok name
  | None -> Error (Syntax_error.expected ~expected:"a simple local name" ~found:token)

let fact_name token = match written_name token with
  | Some name when is_contextual name -> Ok name
  | Some name when reserved_label name -> Error (misuse name "be a label")
  | _ -> local_name token
