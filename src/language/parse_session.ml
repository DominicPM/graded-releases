[@@@warning "+4"]

open Kernel
open Parse_types

exception Rejected of Diagnostic.t

(* A callback's exception is not a refusal of the source, even when it uses
   the same exception constructors as the parser. Preserve its backtrace
   across the parser's diagnostic boundaries. *)
let protect_callback = Callback_guard.wrap

let reraise_callback error backtrace = Printexc.raise_with_backtrace error backtrace

module Int_map = Map.Make (Int)

let located ?(code = Diagnostic.Elaboration_failed) range action =
  try action () with Refusal.Refused {reason = message; _} ->
    raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Elaboration range message))

(** {2 Lexing} *)

(** How a declaration reader sees a lexical token: a word, which a name
    and a word of notation are, a type variable, a symbol or a string; past
    the last token, the end. A reader's cursor moves over the lexer's own
    tokens, and each is seen this way only when the reader looks at it. *)
type token = Ident of string | Tyvar_tok of string | Sym of string | Quoted of string | Eof

let word_token name =
  if Ident.word name then Ident name else Sym name

let classify lexicon (token : Lexer.token) = match token.kind with
  | Name name -> if String.contains name '.' then Ident name else word_token name
  | Type_variable name -> Tyvar_tok name
  | String name -> Quoted name
  | Numeral digits -> Sym digits
  | Character _ -> Sym (Lexer.spelling token)
  | Symbol symbol -> (match Math_syntax.token_spelling lexicon symbol with
      | Some token -> word_token token
      | None -> Sym symbol)
  | Heading_title _ | ML_block _ | Documentation _ ->
      Internal_error.violated "a declaration's tokens include a heading, an OCaml block or documentation"

(** A declaration's tokens, without its documentation lines; where the input
    ends; and each block of documentation lines with the index of the token
    after it. *)
type lexed = {
  lexicon : Math_syntax.lexicon;
  tokens : Lexer.token array;
  finish : Source.range;
  blocks : (int * Documentation.block) list;
}

(* With [documentation], documentation lines are gathered into blocks;
   otherwise one is an error, since nothing in the input could be documented
   by it. *)
let lex ?(documentation = false) ?(cancelled = fun () -> false) ~scope notation input =
  let lexicon = Math_syntax.lexicon (Notation.in_scope scope notation) in
  let scanned = Lexer.scan ~documentation ~cancelled ~symbols:(Math_syntax.lexicon_symbols lexicon) input in
  let tokens = ref [] and count = ref 0 and blocks = ref [] and pending = ref [] in
  let close () = if !pending <> [] then (blocks := (!count, Documentation.block (List.rev !pending)) :: !blocks; pending := []) in
  (* Only this kind of token matters here. *)
  Array.iter (fun (token : Lexer.token) -> (match token.kind with
      | Documentation _ -> pending := token :: !pending
      | _ -> close (); tokens := token :: !tokens; incr count) [@warning "-4"]) scanned;
  close ();
  { lexicon; tokens = Array.of_list (List.rev !tokens);
    finish = Source.range input.Source.source input.stop input.stop; blocks = List.rev !blocks }

(** The reader's view of the token at an index, [Eof] past the last. *)
let word_text = function
  | Ident text -> Some text
  | Tyvar_tok _ | Sym _ | Quoted _ | Eof -> None

let symbol_text = function
  | Sym text -> Some text
  | Ident _ | Tyvar_tok _ | Quoted _ | Eof -> None

let type_variable_text = function
  | Tyvar_tok text -> Some text
  | Ident _ | Sym _ | Quoted _ | Eof -> None

let undotted_name = function
  | Tyvar_tok text | Ident text when not (String.contains text '.') -> Some text
  | Tyvar_tok _ | Ident _ | Sym _ | Quoted _ | Eof -> None

let word_or_string_text = function
  | Ident text | Quoted text -> Some text
  | Tyvar_tok _ | Sym _ | Eof -> None

let view lexed index =
  if index < Array.length lexed.tokens then classify lexed.lexicon lexed.tokens.(index) else Eof

(** The views of at most [count] leading tokens, ending with [Eof] when the
    input ends among them. *)
let leading lexed count =
  List.init (min count (Array.length lexed.tokens + 1)) (view lexed)

(** What every reading keeps apart from its own names: the free variables
    of the alias and notation tables, and the names of those variables'
    type variables. *)
type avoidance = { variables : Kernel.term list; type_variables : string list }

(** Every parse, and each of the printer's read-backs, consults the same
    tables, so their avoidance is kept in a small domain-local cache compared
    by identity. *)
let avoidance_cache : (Term_alias.t * Notation.t, avoidance) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(fun (aliases, notation) (aliases', notation') ->
      aliases == aliases' && notation == notation')

let table_avoidance (context : Syntax_context.t) =
  let aliases = context.aliases and notation = context.notation in
  Identity_cache.find_or_compute avoidance_cache (aliases, notation) (fun () ->
      let terms = List.map snd (Term_alias.bindings aliases) @ List.concat_map Mixfix.captures (Notation.mixfixes notation) in
      let variables = Kernel.free_variables_of_list terms in
      let type_variables = List.sort_uniq String.compare
          (List.concat_map (fun v -> List.map Syntax.destruct_type_variable (Kernel.type_variables (Kernel.type_of v))) variables) in
      { variables; type_variables })

(** The basenames of a signature's constants, distinct and grouped by their
    first character, for finding the constant that a free variable's name is
    a near miss of. A signature never changes, so its index is built once,
    when a name is first checked against it, and kept in a small
    domain-local cache compared by identity. Building is linear in the
    number of constants. *)
let basename_cache : (Kernel.signature, (string, string list) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:4 ~same:(==)

(** The first UTF-8 character of a nonempty name. *)
let first_character name =
  let width = match Char.code name.[0] with
    | code when code < 0x80 -> 1
    | code when code < 0xE0 -> 2
    | code when code < 0xF0 -> 3
    | _ -> 4 in
  String.sub name 0 (min width (String.length name))

let constant_basenames signature =
  Identity_cache.find_or_compute basename_cache signature (fun () ->
      let index = Hashtbl.create 1024 and seen = Hashtbl.create 4096 in
      List.iter (fun (name, _) ->
          let basename = match String.rindex_opt name '.' with
            | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1)
            | None -> name in
          if basename <> "" && not (Hashtbl.mem seen basename) then (
            Hashtbl.add seen basename ();
            let key = first_character basename in
            Hashtbl.replace index key (basename :: Option.value ~default:[] (Hashtbl.find_opt index key))))
        (Kernel.constants signature);
      index)

(** Types during inference: user type variables, system type variables to be
    solved, and applied constructors. *)
type pretype = Utv of string | Stv of int | Ptycon of string * pretype list

(** Terms during inference, with the result type of each application.

    A {!Pdict} is a dictionary the source left implicit. It carries the
    constraint itself — the class and the pretype it is needed at — rather
    than an index into a side table, so a discarded candidate reading
    leaves nothing behind and {!select} needs no further state to restore.
    It also carries the variables lexically in scope where the method was
    written, because by the time a declaration is finished the parser's own
    scope has moved on. *)
type preterm =
  | Pvar of string * pretype
  | Pconst of string * pretype
  | Pcomb of preterm * preterm * pretype
  | Pabs of preterm * preterm
  | Pdict of string * pretype * (string * pretype) list * Source.range
  | Pmatch of preterm * (prepattern * preterm) list * pretype * Source.range
and prepattern =
  | PPvariable of preterm
  | PPconstructor of preterm * prepattern list
  | PPor of prepattern * prepattern
  | PPas of prepattern * preterm
  | PPwhen of prepattern * preterm
  | PPliteral of preterm
  | PPalias of Pattern_alias.entry * (simple_type * pretype) list * prepattern list

(** Each name written in the text being read, at its range, with the
    pretype the reading gives it, latest first. Readings that mean
    different things are compared by them. *)
type leaf = { written : Source.range; leaf_type : pretype; variable : bool }

type alias_instance = {
  placeholder : string;
  canonical : string;
  value : term;
  types : (simple_type * pretype) list;
  holes : (term * pretype * (string * pretype) list * Source.range) list;
  (** Each hole {!Dictionary.holes} left in [value], with its class type,
      and the variables in scope and the source range where it is resolved. *)
  contracted : bool;
  (** Whether the instance is a proof's term abbreviation, whose value,
      where it is applied, is contracted with its arguments. *)
}

(** The parser state: the remaining tokens, the free variables met so far,
    the variables bound in scope, and the type constructors that are being
    declared and so are not yet in the theory. *)
type state = {
  source : Source.t;
  lexed : lexed;
  (** The tokens and documentation blocks the cursor moves over. *)
  mutable members : member list;
  (** The members read so far, newest first. *)
  mutable claimed_blocks : Documentation.block list;
  (** Only claimed blocks, so undocumented members do not enlarge the
      search for an already claimed documentation block. *)
  mutable consumed : int;
  (** The cursor: the index of the next token. *)
  mutable frees : (string * pretype) list;
  mutable bound : (string * pretype) list;
  mutable coherent_parents : bool;
  pending : (string * simple_type list * simple_type) list;
  scope : Namespace.t;
  mutable declaring_type : (string * pretype list) list;
  mutable declaring_member : string option;
  mutable nonuniform : bool;
  mutable type_parameters : string list option;
  mutable defining : (string list * string * pretype * (string * pretype) list) list;
  mutable recursive_calls : (string * pretype * pretype * Source.range) list option;
  (** [None] while a definition is read as usual, its recursive calls at
      the type of its header. [Some calls] while a clause that failed is
      read again to find out whether it calls its function at another
      instance of that type: each recursive reference is then given a
      fresh instance of its function's type, and [calls] lists, newest
      first, each reference's canonical name, declared type, instance and
      range. *)
  mutable pattern_variables : bool;
  mutable patterned : string list;
  (** The variables a pattern introduced, as a definition's left-hand side
      does: they are bound there explicitly, even though the equation's
      other side reads them as free. *)
  abbreviations : (string * (term * term)) list;
  fixed_types : simple_type list;
  (** The type variables of the variables the context fixes, of the
      propositions it assumes and of the claim being proved, [?thesis] and
      [?case], in which a term abbreviation's value is not polymorphic. *)
  mutable named_aliases : alias_instance list;
  mutable alias_count : int;
  reserved_names : (string, unit) Hashtbl.t;
  spans : (int * int, bool) Hashtbl.t;
  (** Which spans of tokens have been found to read as a term. *)
  delimiters : (int * int, int * (arms:bool -> int -> bool)) Hashtbl.t;
  (** For each fragment taken up to a stop, by the offsets of its text, the
      index of its first token and the stop that ended it, so that whether
      other text would end it at the same place can be asked again. *)
  mutable shared : ((string * Source.range) * pretype) list;
  (** The type of each binder written in a binder slot of the notation
      being elaborated, by name and range, which every abstraction the
      slot labels binds at. *)
}

type snapshot = {
  issued : int;
  solved : pretype Int_map.t;
  free_variables : (string * pretype) list;
  bound_variables : (string * pretype) list;
  observed : (unit -> occurrence) list;
  written_names : leaf list;
  applied_notations : (string * Source.range) list;
  instances : alias_instance list;
  instance_count : int;
  binder_types : ((string * Source.range) * pretype) list;
  made : (int * pretype) Int_map.t;
  defaults : (pretype * string) list;
  probes : (unit -> term option) list;
}

(** Every reading of a choice failed, each for the reasons given. *)
exception Unreadable of Diagnostic.t list

(** A reading being tried on its own met a choice that only the rest of
    the term can settle. *)
exception Undetermined

(** Elaborating a term walked more nodes than its allowance: not a failure
    of the reading being elaborated, which is not dropped for it, but of
    the whole term. *)
exception Oversized of Diagnostic.t

(** How a reading of a choice fared when tried on its own in the state
    where the choice was met: it failed; it elaborated, with its result,
    the state after it and the variables it may have solved kept, or only
    remembered to; or it met a choice it cannot settle alone. *)
type trial = Failed of Diagnostic.t list | Elaborated of preterm * snapshot * int list | Elaborates | Open | Duplicate

(** A trial as remembered for a later meeting of the same choice in an
    equivalent state, without its result. A reading that elaborated
    exactly as an earlier one did is remembered as a duplicate. *)
type outcome = Fails of Diagnostic.t list | Succeeds | Undecided | Duplicates

(** What a choice's readings can depend on in a state: for each name they
    mention, its type if bound and its type if free, and the types of the
    binders of the notation being elaborated, each solved as far as the
    state solves it and with its unsolved variables numbered in order of
    appearance, whether names are read as pattern variables, and the
    type the choice is expected at, with the types of the dictionaries
    still open that the function it is an argument of carries, if the
    enclosing term already fixes one. Readings tried in two states with
    the same view fare alike, since elaboration reads nothing else of the
    state and fresh variables are fresh in both. *)
type view =
  bool * (string * (pretype option * pretype option)) list * ((string * int * int) * pretype) list
  * (pretype * pretype list) option

(** What is remembered of one choice: the names its readings mention, the
    choices within it, and its readings' outcomes by view. *)
type memory = {
  names : string list;
  within : int list;
  outcomes : (view, outcome list) Hashtbl.t;
}

(** The exploration of packed syntax's readings: depth first, elaborating
    the whole term again for each branch. [forced] are the readings to
    take at the first branching choices met, in the order met, [found]
    the number of readings left at each branching choice met beyond them,
    newest first, and [trying] how many trials enclose the elaboration.
    [deferred] counts the choices a trial met and could not settle alone,
    which it read as a value of unknown type so as to go on checking the
    rest of its reading. [walked] counts the nodes this exploration has
    elaborated, which may not pass [allowance], the term's
    ({!Math_syntax.parse_term}). [memories], the [choices] met by identity, and the failures of the
    readings dropped, which are those of every reading that takes them,
    are shared by all the branches. *)
type search = {
  forced : int list;
  mutable met : int;
  mutable found : int list;
  mutable trying : int;
  mutable deferred : int;
  mutable walked : int;
  allowance : int;
  memories : (int, (Math_syntax.term * memory) list) Hashtbl.t;
  choices : (int, Math_syntax.term) Hashtbl.t;
  dropped : Diagnostic.t list ref;
}

(** A reading's result as its trial's state solves it, compared by
    value: a dictionary by where it was written. *)
type traced =
  | Traced_variable of string * pretype
  | Traced_constant of string * pretype
  | Traced_application of traced * traced * pretype
  | Traced_abstraction of traced * traced
  | Traced_dictionary of string * pretype * (string * pretype) list * int * int

(** How a preferred notation settles several meanings. *)
type preference =
  | Preferred of int  (** the meaning at this position is taken *)
  | Unequal of string  (** it would decide, but the meanings type the text unequally, as this says *)
  | Undecided

(** One parse: the syntax it reads against, how it learns it has been
    cancelled, and what inference has found so far. Each parse owns its
    inference tables, so concurrent and nested parses cannot reset another
    parse's bindings. *)
type session = {
  context : Syntax_context.t;
  cancelled : unit -> bool;
  signature : Kernel.signature;
  notation : Notation.t;
  classes : Class_registry.state;
  occurrences : (unit -> occurrence) list ref;
  assumption_ranges : Source.range list ref;
  (** Where each written [assumes] entry of a lemma lies, label included, in the order written. *)
  obtained_cases : obtained_case list ref;
  declared_defaults : (Ident.t * Type_default.default list) option ref;
  (** The defaults the header of the declaration just read gives its
      constant's type variables, if it gives any. *)
  leaves : leaf list ref;
  notated : (string * Source.range) list ref;
  (** Each notation the reading applied, by name, at the whole text it
      spans, its operands included, latest first. *)
  counter : int ref;
  (** The last system type variable issued. *)
  bindings : pretype Int_map.t ref;
  (** The solved system type variables, kept in a persistent map so that
      a snapshot of them is the map itself rather than a copy. *)
  solving : int list ref;
  (** Every system type variable {!unify} has solved, latest first.  It is
      never restored, so the variables a trial solves are among those it
      added, whatever the trial restored within itself. *)
  built : (type_syntax, simple_type) Hashtbl.t;
  (** The types this parse has built, by their syntax.  A declaration names
      the same few types at most of its subterms, and each is built once. *)
  display_scope : Namespace.t ref;
  (** The scope in which diagnostics name types: that of the latest reading
      this session began. *)
  scope_type_spellings : (Namespace.t * string list) option ref;
  (** The spellings of the type constructors in a scope: each kernel type
      whose namespace is visible there, as short as the scope allows and by
      its basename. They are only wanted when a Latin type variable is read,
      so they are computed then, once for the session's scope. *)
  decided : (int * pretype) Int_map.t ref;
  (** For each choice a reading has decided, by identity, the reading taken
      and its type. *)
  taken_defaults : (pretype * string) list ref;
  (* Defaults taken by a speculative reading are part of its inference state:
     a rejected reading must not contribute notes to a later diagnostic. *)
  search : search option ref;
  reread : (outer:Source.range -> Source.range -> string -> term list) option;
  probe : Source.range option;
  probes : (unit -> term option) list ref;
}

(** A session with nothing yet found. By default it is never cancelled. *)
let start_session ?(cancelled = fun () -> false) ?reread ?probe (context : Syntax_context.t) = {
  context; cancelled;
  signature = context.signature;
  notation = context.notation;
  classes = context.classes;
  occurrences = ref [];
  assumption_ranges = ref [];
  obtained_cases = ref [];
  declared_defaults = ref None;
  leaves = ref [];
  notated = ref [];
  counter = ref 0;
  bindings = ref Int_map.empty;
  solving = ref [];
  built = Hashtbl.create 64;
  display_scope = ref Namespace.empty;
  scope_type_spellings = ref None;
  decided = ref Int_map.empty;
  taken_defaults = ref [];
  search = ref None;
  reread;
  probe;
  probes = ref [];
}

let occurrence session range kind = session.occurrences := (fun () -> {range; kind}) :: !(session.occurrences)

(** {2 Pretypes and unification} *)

let rec pattern_terms = function
  | PPvariable v -> [v]
  | PPconstructor(c,ps) -> c::List.concat_map pattern_terms ps
  | PPor(p,q) -> pattern_terms p @ pattern_terms q
  | PPas(p,v) | PPwhen(p,v) -> v::pattern_terms p
  | PPalias(_,_,ps) -> List.concat_map pattern_terms ps
  | PPliteral l -> [l]

(** A fresh system type variable. *)
let fresh session () =
  incr session.counter;
  Stv !(session.counter)

(** A pretype with every solved system variable replaced by its solution:
    the pretype itself, physically, where it has none, so that a solution
    already resolved is neither copied nor recorded again. *)
let rec resolve session ty =
  match ty with
  | Stv n -> (match Int_map.find_opt n !(session.bindings) with
      | Some t ->
          let resolved = resolve session t in
          if resolved != t then session.bindings := Int_map.add n resolved !(session.bindings);
          resolved
      | None -> ty)
  | Ptycon (c, args) ->
      let resolved = resolve_all session args in
      if resolved == args then ty else Ptycon (c, resolved)
  | Utv _ -> ty

and resolve_all session args =
  match args with
  | [] -> args
  | arg :: rest ->
      let resolved = resolve session arg in
      let others = resolve_all session rest in
      if resolved == arg && others == rest then args else resolved :: others

(** Convert a solved pretype using the supplied names for inference variables. *)
let to_type session name ty =
  let rec syntax = function
    | Utv a -> Named_variable a
    | Stv n -> Named_variable (name n)
    | Ptycon (c, args) -> Named_application (c, List.map syntax args) in
  let syntax = syntax (resolve session ty) in
  match Hashtbl.find_opt session.built syntax with
  | Some ty -> ty
  | None ->
      let ty = make_named_type session.signature syntax in
      Hashtbl.add session.built syntax ty;
      ty

(** The user type variables of a pretype, accumulated. *)
let user_tyvars session ty acc =
  let rec collect acc = function
    | Utv a -> if List.mem a acc then acc else a :: acc
    | Stv _ -> acc
    | Ptycon (_, args) -> List.fold_left collect acc args in
  collect acc (resolve session ty)

(** Names for the type variables that inference leaves unconstrained: [α],
    [β], [γ], and so on in order of first appearance, avoiding [used], the
    type variables of the tables' free variables, and the letters a
    notation claims as literals, as [ε] is the empty resource where the
    separation algebra's notation is in scope: such a letter is read as the
    notation, so a type variable named by it could not be written back. *)
let namer session used =
  let used = used @ (table_avoidance session.context).type_variables in
  let table = Hashtbl.create 8 and next = ref 0 in
  let rec fresh () =
    let i = !next in
    incr next;
    let name = Notation.type_variable i in
    if List.mem name used || Notation.is_literal session.notation name then fresh () else name
  in
  fun n ->
    match Hashtbl.find_opt table n with
    | Some name -> name
    | None ->
        let name = fresh () in
        Hashtbl.add table n name;
        name

(** Diagnostic metadata records only inference variables as flexible;
    written and fixed type variables retain their actual rigidity. *)
let inferred_type session ty =
  let written = user_tyvars session ty [] in
  let rigid = List.map make_type_variable written in
  let ty = to_type session (namer session written) ty in
  {ty; flexible = List.filter (fun variable -> not (Syntax.type_member variable rigid)) (type_variables ty)}

(** Whether a system type variable occurs in a pretype. *)
let rec occurs n ty =
  match ty with Stv m -> m = n | Ptycon (_, args) -> List.exists (occurs n) args | Utv _ -> false

(** Diagnostic types retain unsolved variables, written [?n], rather than
    hiding the conflict. Otherwise they are written as the printer writes
    types: by the type notation in scope spelt in Unicode, as [α → β], and
    else with a constructor before its arguments and its name as short as
    the scope allows, as [list α]. *)
let show_pretype session ty =
  let scope = !(session.display_scope) in
  (* A type notation of literals, arguments and numerals prints; every
     other kind of item is written only in terms. *)
  let printable (declaration : Mixfix.t) = declaration.mode <> Input
    && List.for_all (function
        | Mixfix.Literal _ | Argument _ | Numeral _ -> true
        | Sequence _ | Binder _ | Binders _ | Character _ | Text _ | Category _ -> false) declaration.pattern in
  (* As in the printer, the nearest declaration prints, and of equally
     near ones, one that prints a Unicode symbol. *)
  (* Only some kinds of item matter here; any other kind is handled alike. *)
  let unicode (declaration : Mixfix.t) = List.exists ((function
      | Mixfix.Literal spellings -> String.exists (fun c -> Char.code c >= 128) (Mixfix.spelling ~unicode:true spellings)
      | _ -> false) [@warning "-4"]) declaration.pattern in
  (* Only these shapes of template are matched; anything else fails to match. *)
  let declarations = List.filter_map (fun (declaration : Mixfix.t) -> (match declaration.expansion with
      | Type ((Type_constructor _ | Type_binary _) as template) when printable declaration -> Some (declaration, template)
      | _ -> None) [@warning "-4"]) (Notation.mixfixes (Notation.in_scope scope session.notation))
    |> List.stable_sort (fun ((left : Mixfix.t), _) ((right : Mixfix.t), _) ->
        compare (Notation.proximity scope left, not (unicode left)) (Notation.proximity scope right, not (unicode right))) in
  (* A template's parameters bound to the parts of the type it matches, and
     its numeral slots to the digits of the chain of constructors it
     matches; a template is a constructor at the top, so its parts are
     strictly smaller than the type. *)
  (* Every other pair of shapes is a mismatch. *)
  let rec matches bindings template ty = (match template, ty with
    | Mixfix.Type_parameter slot, ty -> (match List.assoc_opt slot bindings with
        | None -> Some ((slot, `Type ty) :: bindings)
        | Some previous -> if previous = `Type ty then Some bindings else None)
    | Type_constructor (name, arguments), Ptycon (constructor, types)
      when name = constructor && List.length arguments = List.length types ->
        List.fold_left2 (fun bindings argument ty -> Option.bind bindings (fun bindings -> matches bindings argument ty))
          (Some bindings) arguments types
    | Type_binary (base, double, successor, slot), ty ->
        let split = function Ptycon (constructor, types) -> Some (constructor, types) | Stv _ | Utv _ -> None in
        Option.map (fun digits -> (slot, `Digits digits) :: bindings)
          (Mixfix.type_numeral ~split ~base ~double ~successor ty)
    | _ -> None) [@warning "-4"] in
  let exists name = Type_alias.mem name session.context.type_aliases ||
    Option.is_some (type_arity_opt session.signature name) in
  let aliases = Type_alias.printable scope session.context.type_aliases in
  let split = function Ptycon (constructor, arguments) -> Some (constructor, arguments) | Utv _ | Stv _ -> None in
  let name = Namespace.display scope ~exists in
  let parenthesise wanted text = if wanted then "(" ^ text ^ ")" else text in
  let rec show level ty =
    let alias = List.find_map (fun entry ->
        Option.map (fun arguments -> entry, arguments)
          (Type_alias.match_arguments ~split ~equal:(=) entry ty)) aliases in
    let notation = List.find_map (fun (declaration, template) ->
        Option.map (fun bindings -> declaration, template, bindings) (matches [] template ty)) declarations in
    let notation = match alias, notation with
      | Some (entry, _), Some (_, template, _) when Type_alias.specificity entry > Mixfix.type_specificity template -> None
      | _ -> notation in
    match notation with
    | Some (declaration, _, bindings) ->
        (* Only a printable declaration's items occur here. *)
        parenthesise (level > declaration.precedence) (String.concat " " (List.map (function
            | Mixfix.Argument (slot, precedence) ->
                (match List.assoc slot bindings with `Type ty -> show precedence ty | `Digits _ -> assert false)
            | Numeral slot -> (match List.assoc slot bindings with `Digits digits -> digits | `Type _ -> assert false)
            | Literal spellings -> Mixfix.spelling ~unicode:true spellings
            | Sequence _ | Binder _ | Binders _ | Character _ | Text _ | Category _ ->
                Internal_error.violated "a printed type notation has an item of a term notation") declaration.pattern))
    | None -> match alias with
      | Some (entry, arguments) ->
          parenthesise (arguments <> [] && level > Mixfix.application_precedence)
            (String.concat " " (name (Ident.to_string entry.Type_alias.name) :: List.map (show Mixfix.atom_precedence) arguments))
      | None -> match ty with
      | Utv s -> s
      | Stv n -> "?" ^ string_of_int n
      | Ptycon (constructor, []) -> name constructor
      | Ptycon (constructor, arguments) ->
          parenthesise (level > Mixfix.application_precedence)
            (String.concat " " (name constructor :: List.map (show Mixfix.atom_precedence) arguments)) in
  show 0 ty

(** Why two pretypes cannot be made equal, written out only when reported. *)
type mismatch = Circular | Different of pretype * pretype

(** Extend {!bindings} to make two pretypes equal, or say why they cannot be;
    what was solved before a mismatch stays solved. *)
let rec solve session t1 t2 =
  (* Every other pair of shapes is a mismatch. *)
  ((match (resolve session t1, resolve session t2) with
  | Stv n, Stv m when n = m -> None
  | Stv n, t | t, Stv n ->
      if occurs n t then Some Circular
      else (session.bindings := Int_map.add n t !(session.bindings); session.solving := n :: !(session.solving); None)
  | Utv a, Utv b when a = b -> None
  | Ptycon (c, a1), Ptycon (d, a2) when c = d && List.length a1 = List.length a2 -> solve_all session a1 a2
  | a, b -> Some (Different (a, b))) [@warning "-4"])

and solve_all session left right =
  match left, right with
  | a :: left, b :: right ->
      (match solve session a b with
       | None -> solve_all session left right
       | Some _ as mismatch -> mismatch)
  | [], _ | _, [] -> None

let unify session t1 t2 =
  match solve session t1 t2 with
  | None -> ()
  | Some Circular -> Refusal.refuse "circular type"
  | Some (Different (a, b)) -> Refusal.refuse ("cannot unify " ^ show_pretype session a ^ " with " ^ show_pretype session b)

let unifies session t1 t2 = Option.is_none (solve session t1 t2)

(** The function pretype. *)
let pfun a b = Ptycon ("fun", [ a; b ])

(** The pretype of a type, keeping its type variables. *)
let rec of_type ty =
  match ty with Kernel.Type_variable a -> Utv a | Type_application ({name = c; _}, args, _) -> Ptycon (c, List.map of_type args)

(** A fresh instance of a constant's generic type. *)
let instance session ty =
  let tbl = Hashtbl.create 4 in
  let rec go ty =
    match ty with
    | Kernel.Type_variable s -> (
        match Hashtbl.find_opt tbl s with
        | Some t -> t
        | None ->
            let t = fresh session () in
            Hashtbl.add tbl s t;
            t)
    | Type_application ({name = c; _}, args, _) -> Ptycon (c, List.map go args)
  in
  go ty

(** The pretype of a preterm. *)
let rec pretype_of = function
  | Pvar (_, ty) | Pconst (_, ty) | Pcomb (_, _, ty) | Pdict (_, ty, _, _) | Pmatch (_, _, ty, _) -> ty
  | Pabs (v, b) -> pfun (pretype_of v) (pretype_of b)

(** An application, unifying the function's domain with the argument's type. *)
let pcomb session f x =
  let r = fresh session () in
  unify session (pretype_of f) (pfun (pretype_of x) r);
  Pcomb (f, x, r)

(** A constant at a fresh instance of its generic type, with a dictionary
    hole for each class its declaration constrains.

    This is the only place a dictionary is generated, which is why notation
    needs no change: an infix, a mixfix expansion and a bare name all reach
    a constant through here. It deliberately does not cover the explicit
    [@c(name, ty)] form, which therefore remains a dictionary-free escape
    hatch and a lossless one. *)
let pconst session ?(bound = []) ~range c =
  List.fold_left (fun head class_ ->
      match resolve session (pretype_of head) with
      | Ptycon ("fun", [domain; _]) ->
          pcomb session head (Pdict (Ident.to_string class_, domain, bound, range))
      | Utv _ | Stv _ | Ptycon _ -> Refusal.refuse (c ^ " takes no dictionary of " ^ Ident.to_string class_))
    (Pconst (c, instance session (constant_type session.signature c)))
    (Dictionary.arguments session.context c)

(** {2 The parser state} *)

(** The range of the token the cursor stands on, for the constants a
    declaration reader generates itself rather than reads. *)
let location st index =
  if index < Array.length st.lexed.tokens then st.lexed.tokens.(index).range else st.lexed.finish

let cursor st = location st st.consumed

(** The range of the token just read, or of the first if none has been. *)
let previous st = location st (max 0 (st.consumed - 1))

(** The range of the tokens read from the index [first] up to the cursor,
    or of the token at [first] if none has been read since. *)
let read_since st first =
  if st.consumed <= first then location st first
  else Source.range st.source (location st first).start (location st (st.consumed - 1)).stop

(** Refuse a declaration's text at [range] as not of the form the
    declaration takes. *)
let malformed range message =
  raise (Rejected (Diagnostic.error ~code:Diagnostic.Parse_expected ~phase:Diagnostic.Parsing range message))

(** Refuse, at [range], a declaration of a well-formed shape that breaks a
    rule of declarations of its kind. *)
let refused range message =
  raise (Rejected (Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration range message))

(** Run the check of a declaration read at [range], refusing the
    declaration there, as {!refused} does, when the check refuses it. *)
let checked range check =
  try check () with Refusal.Refused {reason = message; _} -> refused range message

(** The token at an index, as the reader sees it. *)
let token_at st index = view st.lexed index

(** The next token. *)
let peek st = token_at st st.consumed

let at_end st = peek st = Eof

(** The next [count] tokens, through the end. *)
let ahead st count = List.init count (fun offset -> token_at st (st.consumed + offset))

(** Consume the next token. *)
let advance st = if st.consumed < Array.length st.lexed.tokens then st.consumed <- st.consumed + 1

(** The lexer's token at the cursor, for saying what was found there. *)
let found st = if st.consumed < Array.length st.lexed.tokens then Some st.lexed.tokens.(st.consumed) else None

(** Refuse the token at the cursor, saying what was expected there and
    what was found. *)
let wanted st expected = malformed (cursor st) (Syntax_error.expected ~expected ~found:(found st))

(** Whether, after a [|], another alternative follows: [false] at the end of
    the input, and it is an error for anything else to stand here. *)
let another_alternative st expected =
  if peek st = Sym "|" then (advance st; true)
  else if at_end st then false
  else wanted st expected

(** Consume a given token, or fail. *)
let expect st tok =
  if peek st = tok then advance st
  else wanted st (match tok with
      | Sym s | Ident s | Tyvar_tok s -> Syntax_error.quoted s
      | Quoted s -> Syntax_error.quoted (Lexer.quote s)
      | Eof -> "the end of the input")

(** The arity of a declared type constructor, if any. *)
let known_arity session c = type_arity_opt session.signature c

(** Signature lookup distinguishes missing names from ambiguous opens: a
    qualified name that names nothing is [None], and any other name that
    names nothing is itself. *)
let resolved_name st exists name =
  match Namespace.resolve st.scope ~exists (Ident.of_string name) with
  | Some id -> Some (Ident.to_string id)
  | None -> if String.contains name '.' then None else Some name

let unknown_qualified name = "unknown qualified name " ^ name

let resolve_name st exists name =
  match resolved_name st exists name with
  | Some name -> name
  | None -> Refusal.refuse (unknown_qualified name)

let type_name session st name =
  match List.find_opt (fun (canonical, _) ->
      name = canonical || name = Ident.basename (Ident.of_string canonical)) st.declaring_type with
  | Some (canonical, _) -> canonical
  | None -> resolve_name st (fun c -> known_arity session c <> None || Type_alias.mem c session.context.type_aliases) name

let declared_type st name = List.assoc_opt name st.declaring_type

(** The pending declaration of a type constructor, if any. *)
let pending_type st c = List.find_opt (fun (d, _, _) -> d = c) st.pending

(** A class is resolved against the registry rather than the signature: it
    is a type constructor and its operations are constants, and what the
    registry adds is which constants belong to it. *)
let class_at session st range written =
  let exists c = Class_registry.find session.classes (Ident.of_string c) <> None in
  let class_ = match Namespace.resolve st.scope ~exists written with
    | Some id -> id
    | None ->
        raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_unknown ~phase:Diagnostic.Elaboration range
                           ("unknown class " ^ Ident.to_string written))) in
  occurrence session range (Type_constructor (Ident.to_string class_));
  class_

(** The classes of a sort a dictionary is bound for: those no other class
    of the sort reaches. A subclass's dictionary already carries its
    superclasses', and binding a second would be a different preorder at
    the same type, which is not what [{order, preorder}] means. *)
let sort_basis session sort =
  let sort = Class_registry.superclass_closure session.classes sort in
  List.filter (fun class_ ->
      not (List.exists (fun other ->
          Ident.to_string other <> Ident.to_string class_
          && Class_registry.coercion session.classes ~from:other ~into:class_ <> Class_registry.Unreachable) sort)) sort

(** The dictionary a constraint at a type variable becomes, named by
    {!Instance_spec.dictionary_name}. *)
let dictionary_binding variable class_ =
  (Instance_spec.dictionary_name ~type_class:class_ variable,
   Ptycon (Ident.to_string class_, [ Utv variable ]))

(** A constraint written as a sort becomes a free dictionary variable,
    which a statement universally quantifies like any other. *)
let sorted_dictionary session st variable class_ =
  let name, ty = dictionary_binding variable class_ in
  match List.assoc_opt name st.frees with
  | Some existing -> unify session existing ty
  | None -> st.frees <- (name, ty) :: st.frees

let type_spellings session st =
  let kernel = match !(session.scope_type_spellings) with
    | Some (scope, spellings) when scope == st.scope -> spellings
    | _ ->
        let exists c = known_arity session c <> None || Type_alias.mem c session.context.type_aliases in
        let spellings = List.concat_map (fun (canonical, _) ->
            match Ident.of_string_opt canonical with
            | None -> []
            | Some ident ->
                let parents = List.rev (List.tl (List.rev (Ident.components ident))) in
                if parents <> [] && not (Namespace.visible st.scope (Ident.make parents)) then []
                else
                  [Ident.to_string (Namespace.shorten st.scope ~exists ident); Ident.basename ident]) (types session.signature @ List.map (fun (name, entry) -> name, List.length entry.Type_alias.parameters) (Type_alias.bindings session.context.type_aliases)) in
        session.scope_type_spellings := Some (st.scope, spellings);
        spellings in
  let declaring = List.map (fun (canonical, _) -> Ident.short_spelling canonical) st.declaring_type in
  declaring @ List.map (fun (pending, _, _) -> Ident.short_spelling pending) st.pending @ kernel

(** The type in scope that an unqualified Latin name read as a type
    variable is a near miss of, if any: a misspelt type name is otherwise
    silently a type variable. A name of fewer than three letters, as [a]
    is, is a deliberate type variable. *)
let resembled session st name =
  let poll () = if session.cancelled () then raise Control_exception.Cancelled in
  if String.contains name '.' || Spelling.length ~poll name < 3 then None
  else match Spelling.nearest ~poll name (type_spellings session st) with
    | nearest :: _ -> Some nearest
    | [] -> None

(** The constant in scope that an unqualified name read as a free variable
    is a near miss of, if any: a misspelt constant is otherwise silently a
    variable, which a statement then quantifies. A name of fewer than three
    letters, as [xs] is, is a deliberate variable, and so is a pattern's.
    Only constants that begin as the name does are compared, so the work
    is bounded by those, not by the whole signature. A near miss is a
    single slip at every length: one inserted, deleted or substituted code
    point, or two neighbouring ones swapped ({!Spelling.distance} one). Two
    or more edits make another word, as [old_value] is beside [one_value]
    and [powers] beside [powerset], however long the name. For short
    names, a single letter substitution is too weak a signal as well
    ([left] versus [lift]); retain insertions, deletions and
    transpositions. The final inferred type must admit the replacement,
    too. Delay the type test until inference has finished, keeping
    speculative substitutions private. *)
let resembled_constant session st name ty =
  let poll () = if session.cancelled () then raise Control_exception.Cancelled in
  if st.pattern_variables || name = "" || String.contains name '.' || Spelling.length ~poll name < 3 then fun () -> None
  else
    let candidates = Option.value ~default:[]
        (Hashtbl.find_opt (constant_basenames session.signature) (first_character name)) in
    let constant c = Option.is_some (constant_type_opt session.signature c) in
    let strong_enough candidate =
      Spelling.distance ~poll name candidate = 1
      && (Spelling.length ~poll name >= 5 || Spelling.length ~poll name <> Spelling.length ~poll candidate
          ||
          (* Distance one with two changed code points is a transposition. *)
          let rec changed a b count =
            if a = String.length name then count else (
              poll (); Work_budget.step ();
              let x = String.get_utf_8_uchar name a and y = String.get_utf_8_uchar candidate b in
              changed (a + Uchar.utf_decode_length x) (b + Uchar.utf_decode_length y)
                (count + if Uchar.equal (Uchar.utf_decode_uchar x) (Uchar.utf_decode_uchar y) then 0 else 1)) in
          changed 0 0 0 = 2) in
    let candidates = List.filter_map (fun basename ->
        let declared = match Option.map (Namespace.lookup st.scope ~exists:constant) (Ident.of_string_opt basename) with
          | Some (Namespace.Resolved name) -> constant_type_opt session.signature (Ident.to_string name)
          | Some (Namespace.Absent | Namespace.Refused _) | None -> None in
        Option.map (fun ty -> basename, ty) declared) (List.filter strong_enough (Spelling.nearest ~poll name candidates)) in
    fun () ->
      let compatible (_, candidate) =
        let solved = !(session.bindings) and issued = !(session.counter) in
        Fun.protect ~finally:(fun () -> session.bindings := solved; session.counter := issued)
          (fun () -> poll (); unifies session ty (instance session candidate)) in
      Option.map fst (List.find_opt compatible candidates)

(** Elaborate a type syntax tree against the actual signature. Syntax can
    describe an application before constructor arity is known. *)
let elaborate_type session st (syntax : Math_syntax.typ) =
  (* [root] holds of the whole type, through notation, and not of the
     types it is built from. *)
  let rec elaborate ~root (syntax : Math_syntax.typ) =
    if session.cancelled () then raise Control_exception.Cancelled;
    Work_budget.step ();
    located ~code:Diagnostic.Elaboration_type syntax.range (fun () -> match syntax.type_node with
    | Type_notated (name, literals, inner) ->
        List.iter (fun range -> occurrence session range (Notation name)) literals;
        elaborate ~root inner
    | Type_variable name -> occurrence session syntax.range (Type_variable None); Utv name
    | Type_sorted (variable, sort) ->
        if Option.is_some st.type_parameters then Refusal.refuse "a type alias cannot constrain a type variable";
        let sort = List.map (fun (written, range) -> class_at session st range written) sort in
        List.iter (sorted_dictionary session st variable) (sort_basis session sort);
        Utv variable
    | Type_constructor (name, arguments) -> Ptycon (name, List.map (elaborate ~root:false) arguments)
    | Type_name (written, []) when Option.fold ~none:false ~some:(List.mem (Ident.to_string written)) st.type_parameters ->
        occurrence session syntax.range (Type_variable None); Utv (Ident.to_string written)
    | Type_name (written, arguments) ->
        let name = type_name session st (Ident.to_string written) in
        if not (Type_alias.mem name session.context.type_aliases) then
        occurrence session syntax.range (if declared_type st name <> None || pending_type st name <> None || known_arity session name <> None then Type_constructor name
                                 else Type_variable (if arguments = [] then resembled session st name else None));
        let arguments = List.map (elaborate ~root:false) arguments in
        let arity expected =
          if List.length arguments <> expected then
            Refusal.refuse (Printf.sprintf "type constructor %s expects %d arguments, got %d"
              name expected (List.length arguments)) in
        match Type_alias.find name session.context.type_aliases with
        | Some entry ->
            if List.length arguments <> List.length entry.parameters then
              Refusal.refuse (Printf.sprintf "type alias %s expects %d arguments, got %d"
                          name (List.length entry.parameters) (List.length arguments));
            (* A recursive datatype's own constructor is not in the kernel
               signature yet. Such an occurrence still links its alias but
               has only its generic declaration until the type is published. *)
            session.occurrences := (fun () ->
                let arguments = try Some (List.map (to_type session (fun n -> "__alias_" ^ string_of_int n)) arguments)
                  with Refusal.Refused _ -> None in
                {range=syntax.range; kind=Type_alias (name, arguments)}) :: !(session.occurrences);
            let substitution = List.combine entry.parameters arguments in
            let rec expand ty =
              Work_budget.step ();
              match ty with
              | Kernel.Type_variable parameter -> List.assoc parameter substitution
              | Type_application (constructor, types, _) -> Ptycon (constructor.name, List.map expand types) in
            expand entry.body
        | None -> match declared_type st name, pending_type st name, known_arity session name with
        | Some parameters, _, _ ->
            arity (List.length parameters);
            (* Any other argument than a declared parameter, as [α × α] in
               [seq (α × α)], makes the type nonuniform, which only a
               datatype's field of exactly that type may be: say so here,
               where unification would otherwise refuse it as an unrelated
               type mismatch. *)
            let regular = not (List.exists2 (fun argument parameter -> match resolve session argument with
                | Stv _ -> false
                | (Utv _ | Ptycon _) as resolved -> resolved <> parameter) arguments parameters) in
            if regular then List.iter2 (unify session) arguments parameters
            else if not (st.nonuniform && root) then begin
              let member = Option.fold ~none:"" ~some:(fun member -> member ^ ": ") st.declaring_member in
              let reason = if st.nonuniform
                then "a nonuniform occurrence is supported only as a field of its own, not inside another type"
                else "a non-regular type, which needs polymorphic recursion, is supported only as a datatype" in
              raise (Rejected (Diagnostic.error ~code:Diagnostic.Datatype_non_regular ~phase:Diagnostic.Declaration syntax.range
                (Printf.sprintf "%sthe recursive occurrence %s must use the declared parameters, as %s: %s"
                   member (show_pretype session (Ptycon (name, arguments)))
                   (show_pretype session (Ptycon (name, parameters))) reason)))
            end;
            Ptycon (name, arguments)
        | None, Some (_, parameters, ty), _ ->
            arity (List.length parameters);
            List.iter2 (fun argument parameter -> unify session argument (of_type parameter)) arguments parameters;
            of_type ty
        | None, None, Some count -> arity count; Ptycon (name, arguments)
        | None, None, None ->
            if arguments <> [] then Refusal.refuse ("unknown type constructor " ^ name);
            Utv name) in
  elaborate ~root:true syntax

(** Resolve an identifier: a bound variable, else a declared constant, else
    a free variable sharing its type with its other occurrences. *)
let free_variable session st x =
  match List.assoc_opt x st.frees with
  | Some ty -> Pvar (x, ty)
  | None ->
      let ty = fresh session () in
      st.frees <- (x, ty) :: st.frees;
      Pvar (x, ty)

(** Instantiate only the polymorphic part of an alias. Types occurring in
    captured parameters stay rigid. Delayed, capture-avoiding substitution
    keeps those parameters distinct from binders at the use site. *)
let named_alias session ?range ?(rigid = []) ?(contracted = false) st canonical value =
  if not (Signature.admits_term session.signature value) then
    Refusal.refuse "term abbreviation belongs to a different signature";
  (* A generic dictionary is resolved where the value is used, at the type
     it is used at: its holes are no rigid parameters. *)
  let value, holes = Dictionary.holes session.context value in
  let rigid = rigid @ List.concat_map term_type_variables
      (List.filter (fun v -> not (List.exists (term_equal v) holes)) (free_variables value)) in
  let types = List.map (fun ty -> ty, if List.exists (type_equal ty) rigid then of_type ty else fresh session ())
      (term_type_variables value) in
  let rec typ = function
    | Kernel.Type_variable _ as ty -> snd (List.find (fun (variable, _) -> type_equal variable ty) types)
    | Type_application ({name; _}, args, _) -> Ptycon (name, List.map typ args) in
  let rec choose i =
    let name = "__named_abbreviation_" ^ string_of_int i in
    if Hashtbl.mem st.reserved_names name then choose (i + 1)
    else (st.alias_count <- i + 1; name) in
  let name = choose st.alias_count in
  let range = match range with Some range -> range | None -> Source.whole st.source in
  let holes = List.map (fun hole -> hole, typ (type_of hole), st.bound, range) holes in
  st.named_aliases <- {placeholder = name; canonical; value; types; holes; contracted} :: st.named_aliases;
  Pvar (name, typ (type_of value))

(** The pretype with each of its type variables replaced by a system
    variable, the same for every occurrence of one. *)
let instantiate session ty =
  let variables = ref [] in
  let rec replace = function
    | Utv a ->
        (match List.assoc_opt a !variables with
         | Some instance -> instance
         | None -> let instance = fresh session () in variables := (a, instance) :: !variables; instance)
    | Ptycon (c, args) -> Ptycon (c, List.map replace args)
    | Stv _ as other -> other in
  replace ty

let identifier session st ~range x =
  match List.assoc_opt x st.bound with
  | Some ty -> Pvar (x, ty)
  | None when st.pattern_variables && x = "_" ->
      (* Each wildcard is a variable of its own, which no body can name. *)
      free_variable session st (Printf.sprintf "_\u{00B7}%d" (List.length st.frees))
  | None when st.pattern_variables && not (String.contains x '.') ->
      (* Patterns introduce variables even when an ordinary constant has
         the same spelling. Constructors retain their syntactic role. *)
      (match Namespace.resolve st.scope ~exists:(Syntax_context.is_constructor session.context) (Ident.of_string x) with
       | Some constructor -> pconst session ~bound:st.bound ~range (Ident.to_string constructor)
       | None -> st.patterned <- x :: st.patterned; free_variable session st x)
  | None ->
      match List.find_opt (fun (spellings, _, _, _) -> List.mem x spellings) st.defining with
      (* A recursive occurrence receives the very dictionaries the
         definition took, so recursion is monomorphic in them: the call
         under the definition is at the same instance as the call that
         entered it, which is both the simple rule and the right one. *)
      | Some (_, canonical, ty, context) ->
          (* A clause read again to find its polymorphic calls takes each
             reference at an instance of the declared type of its own. *)
          let ty = match st.recursive_calls with
            | Some calls when context = [] ->
                let instance = instantiate session ty in
                st.recursive_calls <- Some ((canonical, ty, instance, range) :: calls);
                instance
            | Some _ | None -> ty in
          List.fold_left (fun head (d, dictionary) -> pcomb session head (Pvar (d, dictionary)))
            (Pvar (canonical, List.fold_right (fun (_, dictionary) rest -> pfun dictionary rest) context ty))
            context
      | _ ->
          let exists c = Term_alias.mem c session.context.aliases || Option.is_some (constant_type_opt session.signature c) in
          (* A name that names nothing is refused where it is written, as no
             reading of the term around it can mean it. *)
          let c = match resolved_name st exists x with
            | Some c -> c
            | None ->
                raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_unknown ~phase:Diagnostic.Elaboration range
                                   (unknown_qualified x))) in
          match Term_alias.find c session.context.aliases with
          | Some value -> named_alias session st c value
          | None -> match (constant_type_opt session.signature c) with
          | Some _ -> pconst session ~bound:st.bound ~range c
          | None -> free_variable session st x

(* The refusal shows the two types as they were before [pcomb] began to
   unify them, from the solutions then, which a persistent map keeps; they
   are shown only for a refusal, since showing a type shortens every name
   in it, which costs more than the application itself. *)
let application session function_range argument_range f x =
  let before = !(session.bindings) in
  try pcomb session f x with Refusal.Refused {reason = message; _} ->
    let after = !(session.bindings) in
    session.bindings := before;
    let expected = match resolve session (pretype_of f) with
      | Ptycon ("fun", [domain; _]) -> show_pretype session (resolve session domain)
      | (Utv _ | Stv _ | Ptycon _ as other) -> "an argument to " ^ show_pretype session other in
    let actual = show_pretype session (resolve session (pretype_of x)) in
    (* A name that no variable binds is read as the constant it spells, so
       a free variable called [remainder] is the library's function and the
       refusal speaks of functions where the proof meant a value. A variable
       could have been meant only by a name written here, unqualified, as a
       bare name: a numeral, a notation or a qualified name reaches its
       constant too, but never means a variable. *)
    let written c =
      let name = Ident.basename (Ident.of_string c) in
      let inside (outer : Source.range) (inner : Source.range) =
        Source.identity inner.source = Source.identity outer.source
        && outer.start <= inner.start && inner.stop <= outer.stop in
      List.exists (fun (leaf : leaf) ->
          not leaf.variable && (inside function_range leaf.written || inside argument_range leaf.written)
          && Source.slice leaf.written = name) !(session.leaves) in
    (* Only these forms have what is asked for here; any other form has nothing. *)
    let rec head = (function
      | Pconst (c, _) -> Some c
      | Pcomb (g, Pdict _, _) -> head g
      | _ -> None) [@warning "-4"] in
    (* Such a name, as its dictionaries leave it, is a function. *)
    let bare term = match head term with
      | Some c when written c ->
          (match resolve session (pretype_of term) with Ptycon ("fun", _) -> Some c | Utv _ | Stv _ | Ptycon _ -> None)
      | Some _ | None -> None in
    (* Only these forms have what is asked for here; any other form has nothing. *)
    let[@warning "-4"] rec operands found = function
      | Pcomb (g, y, _) ->
          let found = match bare y with
            | Some c -> if List.mem c found then found else found @ [c]
            | None -> operands found y in
          operands found g
      | _ -> found in
    let constants = operands (match bare x with Some c -> [c] | None -> operands [] x) f in
    session.bindings := after;
    let diagnostic = Diagnostic.error ~code:Diagnostic.Elaboration_application ~phase:Diagnostic.Elaboration argument_range message in
    let note c =
      Diagnostic.Explanation
        (Printf.sprintf "“%s” here is the function constant %s, not a variable; declare a variable of that name with fixes, or choose another name"
           (Ident.basename (Ident.of_string c)) c) in
    raise (Rejected {diagnostic with
      related = [{range = function_range; message = "function applied here"}];
      details = Diagnostic.Expected_actual {expected; actual} :: List.map note constants})
