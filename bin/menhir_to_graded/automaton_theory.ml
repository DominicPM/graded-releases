(* The theories of the LR(1) automaton. *)

let tokens_alias = "Tokens"

(* The alias of the grammar in the theory that builds the automaton. *)
let grammar_alias = "Grammar"

let entry_name (model : Model.t) (entry : Model.entry) = model.nonterminals.(entry.entry_nonterminal).nonterminal_name

let names library =
  {
    Trie_text.leaf = Library.use library "leaf";
    node = Library.use library "node";
    just = Library.use library "just";
    nothing = Library.use library "nothing";
  }

let parenthesised text = if String.contains text ' ' then "(" ^ text ^ ")" else text

let symbol_text library terminals nonterminals = function
  | Model.Terminal t -> Library.use library "terminal_symbol" ^ " " ^ Terminals.constructor terminals t
  | Model.Nonterminal n -> Library.use library "nonterminal_symbol" ^ " " ^ nonterminals.(n)

(* A definition whose body is a term given by its lines. *)
let definition ~doc ~name ~typ lines =
  Documentation.doc ~indent:"" doc
  ^ Printf.sprintf "def %s : %s where\n" name typ
  ^ Printf.sprintf "  %s =\n" name
  ^ String.concat "" (List.map (fun line -> line ^ "\n") (Trie_text.indent "    " lines))

(* A theory of the generated directory, with the imports its roles need. *)
let theory library provenance ~name ~documentation ~imports body =
  Theory_text.theory ~bundles:(Numbers.bundles library) provenance ~name ~documentation
    ~imports:(List.map (fun t -> Theory_text.Open (Theory_text.qualified provenance t)) imports
             @ List.map (fun o -> Theory_text.Open o) (Library.owners library))
    body

(* A list of states, as prose. *)
let states_phrase = function
  | [ s ] -> Printf.sprintf "the state %d" s
  | states ->
      let rec phrase = function
        | [ a; b ] -> Printf.sprintf "%d and %d" a b
        | a :: rest -> Printf.sprintf "%d, %s" a (phrase rest)
        | [] -> ""
      in
      "the states " ^ phrase states

(* The distinct rows of a table, numbered from 1 in order of first use: the
   number of each state's row, if it has one, and each row with the states
   that use it. *)
let share rows =
  let numbered = Hashtbl.create 1024 and order = ref [] in
  let ids =
    Array.mapi
      (fun state row ->
        Option.map
          (fun row ->
            match Hashtbl.find_opt numbered row with
            | Some (k, users) ->
                users := state :: !users;
                k
            | None ->
                let k = Hashtbl.length numbered + 1 in
                Hashtbl.replace numbered row (k, ref [ state ]);
                order := row :: !order;
                k)
          row)
      rows
  in
  let distinct =
    List.rev_map
      (fun row ->
        let k, users = Hashtbl.find numbered row in
        (k, row, List.rev !users))
      !order
  in
  (ids, distinct)

(* The lookahead row of a state without a default reduction: its entries by
   terminal code, a shift by the target's key and a reduction by the
   production's. *)
let lookahead_row (model : Model.t) codes index (s : Model.state) =
  let is_end t = model.terminals.(t).terminal_kind = Model.End in
  List.iter (fun (t, _) -> if is_end t then failwith (Printf.sprintf "state %d shifts the end of the input" index)) s.shifts;
  List.iter
    (fun (t, _) ->
      if is_end t then failwith (Printf.sprintf "state %d reduces at the end of the input without a default reduction" index))
    s.reductions;
  match s.default_reduction with
  | Some _ -> None
  | None ->
      Some
        (List.sort compare
           (List.map (fun (t, target) -> (Codes.terminal codes t, `Shift (Codes.state codes target))) s.shifts
           @ List.map (fun (t, p) -> (Codes.terminal codes t, `Reduce (Codes.production p))) s.reductions))

let goto_row codes (s : Model.state) =
  if s.gotos = [] then None
  else Some (List.sort compare (List.map (fun (n, target) -> (Codes.nonterminal codes n, Codes.state codes target)) s.gotos))

let row_literal library entries value =
  Trie_text.literal (names library) ~root:1 ~value:(fun _ v -> [ value v ]) ~comment:(fun _ -> None) (Trie_text.of_list entries)

let action_row_name k = Printf.sprintf "action_row_%d" k
let goto_row_name k = Printf.sprintf "goto_row_%d" k
let part_name j = Printf.sprintf "Part%02d" j
let action_part_name j = "Automaton.ActionRows." ^ part_name j

let rows_theory library provenance ~name ~documentation definitions =
  Library.reset library;
  let body = List.map (fun f -> f ()) definitions in
  let path = String.map (function '.' -> '/' | c -> c) name ^ ".grd" in
  (path, theory library provenance ~name ~documentation ~imports:[] body)

let action_rows_theory library provenance (j, first, last) rows =
  rows_theory library provenance ~name:(action_part_name j)
    ~documentation:
      [
        Printf.sprintf "The lookahead rows of the LR(1) automaton of %s first used by states %d to %d."
          provenance.Theory_text.source first last;
        "Each row is a trie keyed by terminal code, holding a shift by the key of the state shifted to or a \
         reduction by the key of the production reduced; a terminal without an entry is a syntax error. The rows \
         are numbered from 1 in the order of the first state that has each, and the states share them by name.";
      ]
    (List.map
       (fun (k, entries, users) () ->
         let shift = Library.use library "shift" and reduce = Library.use library "reduce" in
         definition ~name:(action_row_name k)
           ~typ:(Library.use library "trie" ^ " " ^ Library.use library "lookahead_action")
           ~doc:(Printf.sprintf "The lookahead row of %s." (states_phrase users))
           (row_literal library entries (function
             | `Shift s -> shift ^ " " ^ Numbers.literal library s
             | `Reduce p -> reduce ^ " " ^ Numbers.literal library p)))
       rows)

(* The early state blocks have much denser lookahead tables than the later
   ones. Bound each part by the number of emitted trie nodes as well as by
   first use, so those dense blocks can check on several workers. *)
let action_row_chunks rows =
  let maximum_nodes = 3500 in
  let rec nodes = function
    | Trie_text.Leaf -> 0
    | Trie_text.Node (left, _, right) -> 1 + nodes left + nodes right in
  let finish current completed =
    match current with [] -> completed | _ -> List.rev current :: completed in
  let rec split count current completed = function
    | [] -> List.rev (finish current completed)
    | ((_, entries, _) as row) :: rest ->
        let cost = nodes (Trie_text.of_list entries) in
        if count + cost > maximum_nodes then
          split cost [row] (finish current completed) rest
        else split (count + cost) (row :: current) completed rest in
  split 0 [] [] rows

let goto_rows_theory library provenance rows =
  rows_theory library provenance ~name:"Automaton.GotoRows"
    ~documentation:
      [
        Printf.sprintf "The distinct rows of gotos of the LR(1) automaton of %s." provenance.Theory_text.source;
        "Each row is a trie keyed by nonterminal code, holding the key of the state that the automaton enters on \
         that nonterminal. The rows are numbered from 1 in the order of the first state that has each, and the \
         states share them by name.";
      ]
    (List.map
       (fun (k, entries, users) () ->
         definition ~name:(goto_row_name k)
           ~typ:(Library.use library "trie" ^ " " ^ Library.use library "num")
           ~doc:(Printf.sprintf "The gotos of %s." (states_phrase users))
           (row_literal library entries (Numbers.settled library)))
       rows)

(* The trie of a block's states, keyed by state, and its literal. *)
let block_literal library codes ~root ~value entries =
  let trie = Trie_text.subtrie (Trie_text.of_list (List.map (fun (i, v) -> (Codes.state codes i, v)) entries)) root in
  Trie_text.literal (names library) ~root ~value:(fun key v -> value (key - Codes.state codes 0) v)
    ~comment:(fun key -> Some (Printf.sprintf "state %d" (key - Codes.state codes 0)))
    trie

(* A list as lines, wrapped. *)
let list_lines items =
  String.split_on_char '\n' (Layout.items ~width:84 ~indent:" " ~separator:";" ~first:"[" ~last:"]" items)

let block_theory library (model : Model.t) terminals codes ~nonterminals ~action_rows ~action_owners ~goto_rows ~past
    ~past_sets provenance (j, first, last) =
  Library.reset library;
  let suffix = Printf.sprintf "part0%d" j in
  let root = 8 + j in
  let in_block f =
    List.filter_map (fun i -> Option.map (fun v -> (i, v)) (f i model.states.(i))) (List.init (last - first + 1) (fun k -> first + k))
  in
  let range = Printf.sprintf "the states %d to %d" first last in
  let trie = Library.use library "trie" and num_type = Library.use library "num" and list = Library.use library "list" in
  let symbol = Library.use library "symbol" and action = Library.use library "action" in
  let actions =
    definition ~name:("actions_" ^ suffix) ~typ:(trie ^ " " ^ action)
      ~doc:(Printf.sprintf "The actions of %s: the subtrie at the key %d of the automaton's actions." range root)
      (block_literal library codes ~root
         ~value:(fun i (s : Model.state) ->
           match (s.default_reduction, action_rows.(i)) with
           | Some p, _ -> [ Library.use library "default" ^ " " ^ Numbers.literal library (Codes.production p) ]
           | None, Some k -> [ Library.use library "lookahead" ^ " " ^ action_row_name k ]
           | None, None -> assert false)
         (in_block (fun _ s -> Some s)))
  in
  let gotos =
    definition ~name:("gotos_" ^ suffix)
      ~typ:(Printf.sprintf "%s (%s %s)" trie trie num_type)
      ~doc:
        (Printf.sprintf
           "The rows of gotos of %s, by their names in `GotoRows`: the subtrie at the key %d of the automaton's gotos."
           range root)
      (block_literal library codes ~root ~value:(fun _ k -> [ goto_row_name k ]) (in_block (fun i _ -> goto_rows.(i))))
  in
  let incoming =
    definition ~name:("incoming_" ^ suffix)
      ~typ:(Printf.sprintf "%s (%s terminal nonterminal)" trie symbol)
      ~doc:
        (Printf.sprintf
           "The incoming symbols of %s that are not initial: the subtrie at the key %d of the automaton's incoming \
            symbols."
           range root)
      (block_literal library codes ~root
         ~value:(fun _ sym -> [ symbol_text library terminals nonterminals sym ])
         (in_block (fun _ (s : Model.state) -> s.incoming)))
  in
  let past_symbols =
    definition ~name:("past_symbols_" ^ suffix)
      ~typ:(Printf.sprintf "%s (%s (%s terminal nonterminal))" trie list symbol)
      ~doc:
        (Printf.sprintf
           "The symbols known to lie below the incoming symbol of %s, nearest first, where any are: the subtrie at \
            the key %d of the automaton's past symbols."
           range root)
      (block_literal library codes ~root
         ~value:(fun _ symbols -> list_lines (List.map (symbol_text library terminals nonterminals) symbols))
         (in_block (fun i _ -> if past.(i) = [] then None else Some past.(i))))
  in
  let past_states =
    definition ~name:("past_states_" ^ suffix)
      ~typ:(Printf.sprintf "%s (%s %s)" trie list num_type)
      ~doc:
        (Printf.sprintf
           "The sets of states that may lie below %s, nearest first, by their numbers in `state_sets`: the subtrie \
            at the key %d of the automaton's past states."
           range root)
      (block_literal library codes ~root
         ~value:(fun _ ids -> list_lines (List.map (Numbers.settled library) ids))
         (in_block (fun i _ -> if past_sets.(i) = [] then None else Some past_sets.(i))))
  in
  let action_imports =
    in_block (fun i _ -> Option.map (Array.get action_owners) action_rows.(i))
    |> List.map snd
    |> List.sort_uniq compare
    |> List.map action_part_name
  in
  let name = part_name j in
  let text =
    theory library provenance ~name:("Automaton.States." ^ name)
      ~documentation:
        [
          Printf.sprintf "The part of the LR(1) automaton of %s that holds %s." provenance.source range;
          Printf.sprintf
            "A state's key is its number plus %d, so these states are the subtrie at the key %d of each of the \
             automaton's tables; the comment before each entry gives the state's number. The lookahead rows and \
             the rows of gotos are named from parts of `ActionRows` and from `GotoRows`, respectively."
            (Codes.state codes 0) root;
        ]
      ~imports:(action_imports @ [ "Automaton.GotoRows"; "Grammar" ])
      [ actions; gotos; incoming; past_symbols; past_states ]
  in
  (Printf.sprintf "Automaton/States/%s.grd" name, text)

(* The top of a table, as lines: the nodes above the blocks, which hold
   nothing, on one line when it is short. *)
let joined library codes name =
  let blocks = List.map (fun (j, _, _) -> j) (Codes.blocks codes) in
  let n = names library in
  let rec node key =
    if key >= 8 then [ (if List.mem (key - 8) blocks then Printf.sprintf "%s_part0%d" name (key - 8) else n.leaf) ]
    else
      let left = node (2 * key) and right = node ((2 * key) + 1) in
      if left = [ n.leaf ] && right = [ n.leaf ] then [ n.leaf ]
      else
        let argument = function [ single ] when not (String.contains single ' ') -> [ single ] | lines -> Trie_text.parenthesise lines in
        let lines = (n.node :: Trie_text.indent "  " (argument left)) @ [ "  " ^ n.nothing ] @ Trie_text.indent "  " (argument right) in
        let single = String.concat " " (List.map String.trim lines) in
        if String.length single <= 72 then [ single ] else lines
  in
  node 1

(* The argument lines of a constructor applied to multi-line terms: each
   term on its own lines, two columns further in, parenthesised unless it is
   a single word. *)
let argument_lines = function
  | [ single ] -> [ "  " ^ parenthesised single ]
  | lines -> Trie_text.indent "  " (Trie_text.parenthesise lines)

(* The depth at which the state sets are cut into definitions of their own,
   so that no one term exceeds what the parser reads in a command. *)
let state_set_depth = 4

let certificate_theory library (model : Model.t) codes sets provenance =
  Library.reset library;
  let trie = Library.use library "trie" and list = Library.use library "list" and num_type = Library.use library "num" in
  let typ = Printf.sprintf "%s (%s %s)" trie list num_type in
  let whole = Trie_text.of_list sets in
  let first = 1 lsl state_set_depth in
  let part key = Printf.sprintf "state_sets_part%02d" (key - first) in
  let literal ?cut root =
    Trie_text.literal ?cut (names library) ~root
      ~value:(fun _ states ->
        list_lines (List.map (fun s -> Numbers.settled library (Codes.state codes s)) (List.sort_uniq compare states)))
      ~comment:(fun key -> Some (Printf.sprintf "set %d" key))
      (Trie_text.subtrie whole root)
  in
  let parts =
    List.filter_map
      (fun key ->
        if Trie_text.subtrie whole key = Trie_text.Leaf then None
        else
          Some
            (definition ~name:(part key) ~typ
               ~doc:(Printf.sprintf "The state sets in the subtrie at the key %d of the certificate's state sets." key)
               (literal key)))
      (List.init first (fun k -> first + k))
  in
  let start_of (entry : Model.entry) = model.productions.(entry.start_production).lhs in
  let starts =
    Trie_text.literal (names library) ~root:1
      ~value:(fun _ code -> [ Numbers.settled library code ])
      ~comment:(fun key ->
        List.find_map
          (fun (entry : Model.entry) ->
            if Codes.state codes entry.initial_state = key then
              Some
                (Printf.sprintf "state %d: %s" entry.initial_state
                   model.nonterminals.(start_of entry).nonterminal_name)
            else None)
          model.entries)
      (Trie_text.of_list
         (List.map
            (fun (entry : Model.entry) ->
              (Codes.state codes entry.initial_state, Codes.nonterminal codes (start_of entry)))
            model.entries))
  in
  let certificate =
    definition ~name:"certificate"
      ~typ:(Library.use library "annotation_type")
      ~doc:
        (Printf.sprintf
           "The certificate of safety of the LR(1) automaton of %s: the past states of every state that is not \
            initial, joining the blocks; the state sets, keyed by their numbers, those below %d here and the \
            subtries at the keys %d to %d in the definitions `state_sets_part00` onwards; and the code of the \
            start symbol of every initial state."
           provenance.Theory_text.source first first ((2 * first) - 1))
      (Library.use library "annotation"
      :: List.concat_map argument_lines
           [
             joined library codes "past_states";
             literal ~cut:(fun key -> if key >= first then Some (part key) else None) 1;
             starts;
           ])
  in
  let text =
    theory library provenance ~name:"Automaton.Certificate"
      ~documentation:
        [
          Printf.sprintf "The certificate of safety of the LR(1) automaton of %s." provenance.source;
          "For every state that is not initial, its past states name, nearest first, the sets of states that may \
           lie below it on the stack, one for each of its past symbols and one for the state below the deepest; \
           the blocks of states hold them, and the certificate joins them. Each distinct set is numbered once, \
           from 1, in the order of its first use, and is the strictly ascending list of the keys of its states; \
           the comment before each gives its number. The sets are cut into subtries defined on their own, so that \
           no one term is too long to read. Every initial state accepts the start symbol of its entry point, \
           whose code the certificate gives.";
        ]
      ~imports:(List.map (fun (j, _, _) -> Printf.sprintf "Automaton.States.Part0%d" j) (Codes.blocks codes))
      (parts @ [ certificate ])
  in
  ("Automaton/Certificate.grd", text)

let basic_theory library (model : Model.t) codes ~nonterminals provenance =
  Library.reset library;
  (* The automaton's fields that the grammar supplies are written with its
     alias, since the automaton's projections share their names; its tables
     are joined in place, so that the theory defines no name a projection
     has. *)
  let automaton =
    definition ~name:"automaton"
      ~typ:(Library.use library "automaton_type" ^ " terminal nonterminal")
      ~doc:
        (Printf.sprintf
           "The LR(1) automaton that Menhir builds for %s: the codes and productions of the grammar, then the \
            actions, the gotos, the incoming symbol and the past symbols of every state, keyed by state, which \
            join the blocks."
           provenance.Theory_text.source)
      ((String.concat " "
          (Library.use library "automaton"
          :: List.map (fun f -> grammar_alias ^ "." ^ f) [ "terminal_code"; "nonterminal_code"; "productions" ]))
      :: List.concat_map (fun name -> argument_lines (joined library codes name)) [ "actions"; "gotos"; "incoming"; "past_symbols" ])
  in
  let parser_type =
    Library.apply library "parser_type"
      [ parenthesised (Library.apply library "located_token" [ tokens_alias ^ ".token" ]); "terminal"; "nonterminal" ]
  in
  let parser (entry : Model.entry) =
    let name = entry_name model entry in
    let start = model.productions.(entry.start_production).lhs in
    definition ~name ~typ:parser_type
      ~doc:
        (Printf.sprintf
           "The parser of the entry point %s: it reads tokens with their locations, from the initial state %d, and \
            accepts a sentence of %s when it reduces the start symbol %s."
           (Documentation.code name) entry.initial_state (Documentation.code name)
           (Documentation.code model.nonterminals.(start).nonterminal_name))
      [
        String.concat " "
          [
            Library.use library "parser";
            parenthesised (Library.apply library "classify_located" [ "kind" ]);
            "automaton";
            Numbers.literal library (Codes.state codes entry.initial_state);
            nonterminals.(start);
          ];
      ]
  in
  let body = automaton :: List.map parser model.entries in
  let text =
    Theory_text.theory ~bundles:(Numbers.bundles library) provenance ~name:"Automaton.Basic"
      ~documentation:
        [
          Printf.sprintf "The LR(1) automaton of %s, and a parser for each of its entry points." provenance.source;
          (let last = List.fold_left (fun m (j, _, _) -> max m j) 0 (Codes.blocks codes) in
           Printf.sprintf
             "The tables join the blocks of states that the theories `States.Part00` to `States.Part%02d` hold: a \
              state's key is its number plus a fixed power of two, so that the subtrie at each key from 8 to %d \
              holds one block, and the nodes above them hold nothing."
             last (8 + last));
        ]
      ~imports:
        (Theory_text.Qualified (Theory_text.qualified provenance "Tokens", tokens_alias)
         :: Theory_text.Open_as (Theory_text.qualified provenance "Grammar", grammar_alias)
         :: List.map
              (fun t -> Theory_text.Open (Theory_text.qualified provenance t))
              (List.map (fun (j, _, _) -> Printf.sprintf "Automaton.States.Part0%d" j) (Codes.blocks codes))
        @ List.map (fun o -> Theory_text.Open o) (Library.owners library))
      body
  in
  ("Automaton/Basic.grd", text)

(* A directory's umbrella, which re-exports its members in alphabetical
   order and declares nothing. *)
let umbrella provenance ~directory ~description members =
  let name = String.concat "." (directory @ [ List.nth directory (List.length directory - 1) ]) in
  let text =
    Documentation.paragraphs ~indent:""
      [
        description;
        Printf.sprintf "This theory is generated from %s by bin/menhir_to_graded; regenerate it rather than editing it."
          provenance.Theory_text.source;
      ]
    ^ Printf.sprintf "theory %s where\n\n" (Theory_text.qualified provenance name)
    ^ String.concat ""
        (List.map
           (fun m -> Printf.sprintf "import %s public\n" (Theory_text.qualified provenance (String.concat "." directory ^ "." ^ m)))
           (List.sort compare members))
  in
  (String.concat "/" directory ^ "/" ^ List.nth directory (List.length directory - 1) ^ ".grd", text)

let theories library (model : Model.t) terminals codes ~nonterminals provenance =
  let past = Annotations.past_symbols model in
  let past_states = Annotations.past_states model past in
  (* Number each distinct set of states once, from 1, in order of first use. *)
  let numbered = Hashtbl.create 1024 and sets = ref [] in
  let id states =
    let states = List.sort_uniq compare states in
    match Hashtbl.find_opt numbered states with
    | Some k -> k
    | None ->
        let k = Hashtbl.length numbered + 1 in
        Hashtbl.replace numbered states k;
        sets := (k, states) :: !sets;
        k
  in
  let past_sets = Array.map (List.map id) past_states in
  let action_rows, distinct_actions = share (Array.mapi (lookahead_row model codes) model.states) in
  let goto_rows, distinct_gotos = share (Array.map (goto_row codes) model.states) in
  let state_blocks = Codes.blocks codes in
  let action_owners = Array.make (List.length distinct_actions + 1) 0 in
  let action_parts =
    List.concat_map
      (fun (_, first, last) ->
        let rows = List.filter (fun (_, _, users) ->
            let first_use = List.hd users in
            first <= first_use && first_use <= last) distinct_actions in
        List.map (fun rows -> first, last, rows) (action_row_chunks rows))
      state_blocks
    |> List.mapi (fun part (first, last, rows) ->
        List.iter (fun (row, _, _) -> action_owners.(row) <- part) rows;
        part_name part, action_rows_theory library provenance (part, first, last) rows)
  in
  let blocks =
    List.map
      (block_theory library model terminals codes ~nonterminals ~action_rows ~action_owners ~goto_rows ~past
         ~past_sets provenance)
      state_blocks
  in
  List.map snd action_parts
  @ [ goto_rows_theory library provenance distinct_gotos ]
  @ blocks
  @ [
      certificate_theory library model codes (List.rev !sets) provenance;
      basic_theory library model codes ~nonterminals provenance;
      umbrella provenance ~directory:[ "Automaton"; "States" ]
        ~description:(Printf.sprintf "The blocks of states of the LR(1) automaton of %s." provenance.source)
        (List.map (fun (j, _, _) -> Printf.sprintf "Part0%d" j) (Codes.blocks codes));
      umbrella provenance ~directory:[ "Automaton"; "ActionRows" ]
        ~description:(Printf.sprintf "The distinct lookahead rows of the LR(1) automaton of %s." provenance.source)
        (List.map fst action_parts);
      umbrella provenance ~directory:[ "Automaton" ]
        ~description:(Printf.sprintf "The LR(1) automaton of %s." provenance.source)
        [ "ActionRows.ActionRows"; "Basic"; "Certificate"; "GotoRows"; "States.States" ];
    ]
