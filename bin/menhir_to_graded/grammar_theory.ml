(* The theory of the grammar. *)

let tokens_alias = "Tokens"

(* A datatype with a documented constructor per line. *)
let datatype library ~doc ~name constructors =
  Documentation.doc ~indent:"" doc
  ^ Printf.sprintf "data %s\n" name
  ^ String.concat ""
      (List.mapi
         (fun i (summary, constructor) ->
           Documentation.doc ~indent:"  " summary ^ Printf.sprintf "  %s %s\n" (if i = 0 then "=" else "|") constructor)
         constructors)
  ^ Printf.sprintf "  deriving %s\n" (Library.use library "decidable_equality")

(* A function by one equation per constructor. *)
let by_constructors ~doc ~signature equations =
  let count = List.length equations in
  Documentation.doc ~indent:"" doc ^ signature ^ " where\n"
  ^ String.concat "" (List.mapi (fun i equation -> "  " ^ equation ^ (if i < count - 1 then " |" else "") ^ "\n") equations)

let names library =
  {
    Trie_text.leaf = Library.use library "leaf";
    node = Library.use library "node";
    just = Library.use library "just";
    nothing = Library.use library "nothing";
  }

let terminal_type library (terminals : Terminals.t) =
  datatype library ~name:"terminal"
    ~doc:"A terminal of the grammar: the kind of a token, without the value it carries, or Menhir's error terminal."
    (List.map (fun (t : Terminals.terminal) -> (Terminals.summary t, t.row.constructor)) terminals)

let kind (terminals : Terminals.t) arguments =
  let tokens = List.filter (fun (t : Terminals.terminal) -> t.token) terminals in
  by_constructors ~doc:"The terminal of a token: which token it is, forgetting its value."
    ~signature:(Printf.sprintf "fun kind : %s.token → terminal" tokens_alias)
    (List.map
       (fun (t : Terminals.terminal) ->
         let arity = List.length (Option.value ~default:[] (List.assoc_opt t.row.token arguments)) in
         let name = tokens_alias ^ "." ^ t.row.constructor in
         let pattern = if arity = 0 then name else "(" ^ String.concat " " (name :: List.init arity (fun _ -> "_")) ^ ")" in
         Printf.sprintf "kind %s = %s" pattern t.row.constructor)
       tokens)

let nonterminal_type library (model : Model.t) codes nonterminals =
  let summary (n : Model.nonterminal) =
    if n.start then
      let base = String.sub n.nonterminal_name 0 (String.length n.nonterminal_name - 1) in
      Printf.sprintf "The start symbol %s that Menhir adds for the entry point %s." (Documentation.code n.nonterminal_name)
        (Documentation.code base)
    else Printf.sprintf "The nonterminal %s." (Documentation.code n.nonterminal_name)
  in
  datatype library ~name:"nonterminal"
    ~doc:
      "A nonterminal of the grammar, as Menhir built the automaton for it: an instance of a parameterised \
       nonterminal is a nonterminal of its own, and an inlined one is none."
    (List.map (fun i -> (summary model.nonterminals.(i), nonterminals.(i))) (Codes.nonterminal_order codes))

let terminal_code library (terminals : Terminals.t) =
  let num_type = Library.use library "num" in
  by_constructors
    ~doc:"The code of a terminal, which keys the automaton's tables: its position in the `terminal` datatype, from 1."
    ~signature:(Printf.sprintf "fun terminal_code : terminal → %s" num_type)
    (List.mapi (fun position (t : Terminals.terminal) -> Printf.sprintf "terminal_code %s = %s" t.row.constructor (Numbers.literal library (position + 1))) terminals)

let nonterminal_code library codes nonterminals =
  let num_type = Library.use library "num" in
  by_constructors
    ~doc:
      "The code of a nonterminal, which keys the automaton's tables: its position in the `nonterminal` datatype, \
       from 1."
    ~signature:(Printf.sprintf "fun nonterminal_code : nonterminal → %s" num_type)
    (List.map
       (fun i -> Printf.sprintf "nonterminal_code %s = %s" nonterminals.(i) (Numbers.literal library (Codes.nonterminal codes i)))
       (Codes.nonterminal_order codes))

(* The text of a grammar symbol. *)
let symbol_text library terminals nonterminals = function
  | Model.Terminal t -> Library.use library "terminal_symbol" ^ " " ^ Terminals.constructor terminals t
  | Model.Nonterminal n -> Library.use library "nonterminal_symbol" ^ " " ^ nonterminals.(n)

(* A production as the lines of a pair, its right-hand side wrapped. *)
let production_lines library terminals nonterminals (p : Model.production) =
  let symbols = List.map (symbol_text library terminals nonterminals) p.rhs in
  let single = Layout.items ~width:80 ~indent:"  " ~separator:";" ~first:(Printf.sprintf "(%s, [" nonterminals.(p.lhs)) ~last:"])" symbols in
  if (not (String.contains single '\n')) && Layout.length single <= 80 then [ single ]
  else
    Printf.sprintf "(%s," nonterminals.(p.lhs)
    :: String.split_on_char '\n' (Layout.items ~width:80 ~indent:"  " ~separator:";" ~first:" [" ~last:"])" symbols)

let productions library (model : Model.t) terminals nonterminals =
  let trie = Trie_text.of_list (List.mapi (fun i p -> (Codes.production i, p)) (Array.to_list model.productions)) in
  let lines =
    Trie_text.literal (names library) ~root:1
      ~value:(fun _ p -> production_lines library terminals nonterminals p)
      ~comment:(fun key -> Some (Printf.sprintf "production %d" (key - 1)))
      trie
  in
  let list = Library.use library "list" and symbol = Library.use library "symbol" and trie_type = Library.use library "trie" in
  Documentation.paragraphs ~indent:""
    [
      "The productions of the grammar, each a nonterminal and the symbols it may be replaced by, numbered from \
       zero in Menhir's order and keyed by their number plus 1; the comment before each gives its number.";
      "The first productions are the start productions, one for each entry point, which replace its start symbol \
       by the entry point's nonterminal.";
    ]
  ^ Printf.sprintf "def productions : %s (nonterminal × %s (%s terminal nonterminal)) where\n" trie_type list symbol
  ^ "  productions =\n"
  ^ String.concat "" (List.map (fun line -> line ^ "\n") (Trie_text.indent "    " lines))

let theory library (model : Model.t) (terminals : Terminals.t) codes ~nonterminals ~arguments provenance =
  Library.reset library;
  let starts = List.length model.entries in
  Array.iteri
    (fun i (p : Model.production) ->
      if model.nonterminals.(p.lhs).start <> (i < starts) then
        failwith (Printf.sprintf "the production %d is out of Menhir's order: the start productions come first" i))
    model.productions;
  let body =
    [
      terminal_type library terminals;
      kind terminals arguments;
      terminal_code library terminals;
      nonterminal_type library model codes nonterminals;
      nonterminal_code library codes nonterminals;
      productions library model terminals nonterminals;
    ]
  in
  Theory_text.theory ~bundles:(Numbers.bundles library) provenance ~name:"Grammar"
    ~documentation:
      [
        Printf.sprintf "The context-free grammar of %s, as Menhir built its automaton." provenance.source;
        "Menhir expands the grammar before building the automaton: each instance of a parameterised nonterminal, \
         such as `list(attribute)`, becomes a nonterminal of its own, each `%inline` nonterminal is substituted \
         into the productions that use it, and each entry point `S` receives a start symbol `S'` and a start \
         production `S' → S`. This is that expanded grammar.";
      ]
    ~imports:
      (Theory_text.Qualified (Theory_text.qualified provenance "Tokens", tokens_alias)
      :: List.map (fun o -> Theory_text.Open o) (Library.owners library))
    body

(* A trie of constructors keyed by their codes, the inverse of a code. *)
let by_code library ~name ~element ~doc entries =
  let lines =
    Trie_text.literal (names library) ~root:1 ~value:(fun _ constructor -> [ constructor ]) ~comment:(fun _ -> None)
      (Trie_text.of_list entries)
  in
  Documentation.doc ~indent:"" doc
  ^ Printf.sprintf "def %s : %s %s where\n" name (Library.use library "trie") element
  ^ Printf.sprintf "  %s =\n" name
  ^ String.concat "" (List.map (fun line -> line ^ "\n") (Trie_text.indent "    " lines))

let decoding_theory library (terminals : Terminals.t) codes ~nonterminals provenance =
  Library.reset library;
  let body =
    [
      by_code library ~name:"terminals_by_code" ~element:"terminal"
        ~doc:"The terminals keyed by their codes, which decodes `terminal_code`."
        (List.mapi (fun position (t : Terminals.terminal) -> (position + 1, t.row.constructor)) terminals);
      by_code library ~name:"nonterminals_by_code" ~element:"nonterminal"
        ~doc:"The nonterminals keyed by their codes, which decodes `nonterminal_code`."
        (List.map (fun i -> (Codes.nonterminal codes i, nonterminals.(i))) (Codes.nonterminal_order codes));
    ]
  in
  Theory_text.theory ~bundles:(Numbers.bundles library) provenance ~name:"Decoding"
    ~documentation:
      [
        Printf.sprintf "The terminals and nonterminals of %s by their codes." provenance.source;
        "Each table is a trie keyed by code, so looking a code up recovers the symbol it codes; that no two \
         symbols share a code follows from this, symbol by symbol.";
      ]
    ~imports:
      (Theory_text.Open (Theory_text.qualified provenance "Grammar")
      :: List.map (fun o -> Theory_text.Open o) (Library.owners library))
    body
