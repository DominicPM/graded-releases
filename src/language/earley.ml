(** Earley items share one prefix node per chart position. Adding a packed
    alternative changes that node, so parents need not be copied or replayed.
    Categories are numbered when the grammar is built, and the chart's
    tables are keyed by integers, so that the work per item is a few integer
    lookups rather than the hashing of names. A production that begins with
    a category is predicted by its left corner: no item stands for it before
    that category completes, so the operators of a notation's precedence
    levels cost nothing at a position where no operand ends. *)
module Words = Shared_table.Make (struct
    type t = unit
    let same () () = true
  end)

type words = Words.t

let words ?(near = Words.empty) list = Words.revise (List.map (fun word -> word, ()) list) near

type token_class = Name | Type_variable | String_literal | Character_literal | Numeral

[@@@warning "+4"]

type terminal =
  | Literal of string
  | Literals of string list
  | Class of token_class
  | Name_except of words
  | Any_except of words
  | Attached of terminal
  | Detached of terminal

type symbol = Terminal of terminal | Nonterminal of string

type 'label production = { name : string; label : 'label; category : string; symbols : symbol list }

(** A terminal prepared for matching. *)
type matcher =
  | Exactly of string
  | One_of of string list
  | Of_class of token_class
  | Name_outside of words
  | Outside of words
  | Bound of bool * matcher  (** whether the token must be left-bound, and what it must be *)

(** One symbol of a production prepared for parsing: a terminal with its
    matcher, or the number of the category expected there. *)
type cell = Read of terminal * matcher | Expect of int

(** A production prepared for parsing, with the number of its category and
    the cells of its body. Its [number] is its own among the rules of its
    grammar, and stays its own in the grammars that extend it: where a rule
    stands among the productions, {!tables.positions} says. *)
type rule = { name : string; body : cell array; category : int; number : int }

let rec matcher = function
  | Literal literal -> Exactly literal
  | Literals literals -> One_of literals
  | Class token_class -> Of_class token_class
  | Name_except excluded -> Name_outside excluded
  | Any_except excluded -> Outside excluded
  | Attached terminal -> Bound (true, matcher terminal)
  | Detached terminal -> Bound (false, matcher terminal)

(** The terminal a binding requirement qualifies. *)
let rec unbound = function
  | Attached terminal | Detached terminal -> unbound terminal
  | (Literal _ | Literals _ | Class _ | Name_except _ | Any_except _) as terminal -> terminal

(** Whether a terminal reads a literal, as a bracket does. *)
let reads_literal terminal = match unbound terminal with
  | Literal _ | Literals _ -> true
  | Class _ | Name_except _ | Any_except _ | Attached _ | Detached _ -> false

(** Tables keyed by non-negative integers, by open addressing with linear
    probing: a lookup allocates nothing, and a binding only its option. *)
module Int_table : sig
  type 'a t

  val create : int -> 'a t

  val find_opt : 'a t -> int -> 'a option

  val mem : 'a t -> int -> bool

  val replace : 'a t -> int -> 'a -> unit

  val remove : 'a t -> int -> unit

  val clear : 'a t -> unit

  val fold : (int -> 'a -> 'b -> 'b) -> 'a t -> 'b -> 'b

  val length : 'a t -> int
end = struct
  (** A key of [-1] marks an empty slot; at most half the slots are full,
      and the slots are a power of two. *)
  type 'a t = { mutable keys : int array; mutable values : 'a option array; mutable size : int }

  let create size =
    let rec capacity slots = if slots >= 2 * size then slots else capacity (2 * slots) in
    let slots = capacity 8 in
    {keys = Array.make slots (-1); values = Array.make slots None; size = 0}

  (* The slot of [key] or of the empty slot ending its probe sequence, from
     a hash mixing the key's high bits into the low ones. *)
  let rec probe keys key mask index =
    let found = keys.(index) in
    if found = key || found = -1 then index else probe keys key mask ((index + 1) land mask)

  let slot keys key =
    let mask = Array.length keys - 1 in
    let mixed = key * 0x1d8e4e27c47d124f in
    probe keys key mask ((mixed lxor (mixed lsr 29)) land mask)

  let find_opt table key =
    let index = slot table.keys key in
    if table.keys.(index) = key then table.values.(index) else None

  let mem table key = table.keys.(slot table.keys key) = key

  let place table key value =
    let index = slot table.keys key in
    table.keys.(index) <- key;
    table.values.(index) <- value

  let replace table key value =
    if key < 0 then invalid_arg "Int_table.replace: negative key";
    let index = slot table.keys key in
    if table.keys.(index) = key then table.values.(index) <- Some value
    else (
      table.keys.(index) <- key;
      table.values.(index) <- Some value;
      table.size <- table.size + 1;
      if 2 * table.size > Array.length table.keys then (
        let keys = table.keys and values = table.values in
        table.keys <- Array.make (2 * Array.length keys) (-1);
        table.values <- Array.make (2 * Array.length keys) None;
        Array.iteri (fun index key -> if key >= 0 then place table key values.(index)) keys))

  (* Place again the keys from [index] up to the next empty slot, which may
     have probed past a slot just emptied. *)
  let rec shift table mask index =
    let key = table.keys.(index) in
    if key >= 0 then (
      let value = table.values.(index) in
      table.keys.(index) <- -1;
      table.values.(index) <- None;
      place table key value;
      shift table mask ((index + 1) land mask))

  (* Empty the slot, then place again the keys after it. *)
  let remove table key =
    let index = slot table.keys key in
    if table.keys.(index) = key then (
      let mask = Array.length table.keys - 1 in
      table.keys.(index) <- -1;
      table.values.(index) <- None;
      table.size <- table.size - 1;
      shift table mask ((index + 1) land mask))

  let clear table =
    if table.size > 0 then (
      Array.fill table.keys 0 (Array.length table.keys) (-1);
      Array.fill table.values 0 (Array.length table.values) None;
      table.size <- 0)

  let length table = table.size

  let fold f table initial =
    let result = ref initial in
    Array.iteri (fun index key ->
        if key >= 0 then match table.values.(index) with
          | Some value -> result := f key value !result
          | None -> ()) table.keys;
    !result
end

(** Rules that some position can read, indexed by what the token there can
    be: the rules reading a literal, under the number of each of its
    spellings; those reading a class of token; and those any token must
    consider. Each list keeps the rules' order; a rule is in one of them. *)
type dispatch = { by_literal : rule list Int_table.t; by_class : rule list array; always : rule list }

(** The rules of one category beginning with a category they share as left
    corner, in rule order, indexed by what can follow the corner. [readers]
    counts those followed by a terminal, which a completion of the corner
    discards unless the next token can read it. *)
type corner_group = { group : int; parent : int; members : rule list; following : dispatch; readers : int }

module Names = Stdlib.Map.Make (String)

(** What parsing asks of a grammar. A table that extends another
    ({!extend}) keeps the numbers the other gave, so that rules, and what is
    prepared of them, serve both; a number may then be of a category or a
    rule that only the earlier grammar had. The arrays are indexed by
    category number, but for [positions]. *)
type tables = {
  numbers : int Names.t;  (** the number of each category *)
  rules : rule list array;  (** each category's rules, the last declared first *)
  positions : int array;  (** by rule number, the place of the rule's production among the productions *)
  literals : int Names.t;  (** the number of each literal spelling *)
  predictions : dispatch array;  (** the rules a prediction of the category must consider *)
  corners : corner_group list array;  (** the rules beginning with the category, grouped by the category they belong to *)
  nullable : bool array;  (** whether the category derives the empty string *)
  groups : int;  (** corner groups numbered so far *)
}

(** The tables, with the production of each rule by its number, and the
    rules by name. *)
type 'label grammar = { tables : tables; productions : 'label production array; named : rule Names.t }

(** What a token class is indexed by in {!dispatch.by_class}. *)
let token_classes = [Name; Type_variable; String_literal; Character_literal; Numeral]

let class_index = function
  | Name -> 0 | Type_variable -> 1 | String_literal -> 2 | Character_literal -> 3 | Numeral -> 4

(** Where a matcher is indexed: under spellings, under a token class, or for
    any token. *)
type index_key = Spellings of string list | Token_class of token_class | Every_token

let rec index_key = function
  | Exactly literal -> Spellings [literal]
  | One_of literals -> Spellings (List.sort_uniq String.compare literals)
  | Of_class token_class -> Token_class token_class
  | Name_outside _ -> Token_class Name
  | Outside _ -> Every_token
  | Bound (_, matcher) -> index_key matcher

(** A dispatch over [rules], each rule at the position [cell] gives,
    [`Read matcher] or [`Always]; lists keep the order of [rules]. *)
let dispatch_of ~literals rules cell =
  let by_literal = Int_table.create 4 and by_class = Array.make (List.length token_classes) [] in
  let always = ref [] in
  List.iter (fun rule -> match cell rule with
      | None -> always := rule :: !always
      | Some matcher -> match index_key matcher with
        | Every_token -> always := rule :: !always
        | Token_class token_class -> by_class.(class_index token_class) <- rule :: by_class.(class_index token_class)
        | Spellings spellings ->
            List.iter (fun spelling ->
                let number = Names.find spelling literals in
                Int_table.replace by_literal number
                  (rule :: Option.value ~default:[] (Int_table.find_opt by_literal number))) spellings) rules;
  (* The prepending above reversed each list. *)
  let reversed = Int_table.create (max 1 (Int_table.length by_literal)) in
  ignore (Int_table.fold (fun number rules () -> Int_table.replace reversed number (List.rev rules)) by_literal ());
  {by_literal = reversed; by_class = Array.map List.rev by_class; always = List.rev !always}

(** Which categories derive the empty string, as a nullable corner completes
    where it is predicted. *)
let nullable_categories rules =
  let nullable = Array.make (Array.length rules) false in
  let changed = ref true in
  let derives_empty (rule : rule) =
    Array.for_all (function Expect category -> nullable.(category) | Read _ -> false) rule.body in
  while !changed do
    changed := false;
    Array.iteri (fun category alternatives ->
        if not nullable.(category) && List.exists derives_empty alternatives then (
          nullable.(category) <- true;
          changed := true)) rules
  done;
  nullable

(** What a prediction of a category considers at a token: its empty rules;
    the rules beginning with a corner, once for each corner that cannot
    complete where it is predicted; and its rules beginning with a terminal
    the token could read. *)
let prediction_dispatch ~literals nullable alternatives =
  let seen = Hashtbl.create 8 in
  let considered = List.filter (fun (rule : rule) ->
      Array.length rule.body = 0
      || match rule.body.(0) with
      | Read _ -> true
      | Expect corner ->
          let first = not (Hashtbl.mem seen corner) in
          Hashtbl.replace seen corner ();
          first || nullable.(corner)) alternatives in
  dispatch_of ~literals considered (fun (rule : rule) ->
      if Array.length rule.body = 0 then None
      else match rule.body.(0) with Read (_, matcher) -> Some matcher | Expect _ -> None)

(** Whether two lists have the same rules, which are compared as objects. *)
let same_rules = List.equal (fun (left : rule) right -> left == right)

(** The rules beginning with one corner, grouped by their category. The
    groups keep the order of [rules], which has each category's rules
    together. A group of [known] with the same rules is kept, and [known]
    itself where every group is. *)
let corner_groups ~literals ~known next_group rules =
  let rec group = function
    | [] -> []
    | (first : rule) :: _ as rules ->
        let members, rest = List.partition (fun (rule : rule) -> rule.category = first.category) rules in
        let made () =
          let readers = List.fold_left (fun count (rule : rule) ->
              if Array.length rule.body > 1 then
                match rule.body.(1) with Read _ -> count + 1 | Expect _ -> count
              else count) 0 members in
          let following = dispatch_of ~literals members (fun (rule : rule) ->
              if Array.length rule.body > 1 then
                match rule.body.(1) with Read (_, matcher) -> Some matcher | Expect _ -> None
              else None) in
          let identity = !next_group in
          incr next_group;
          {group = identity; parent = first.category; members; following; readers} in
        let kept = List.find_opt (fun group -> group.parent = first.category && same_rules group.members members) known in
        (match kept with Some group -> group | None -> made ()) :: group rest in
  let groups = group rules in
  if List.equal ( == ) groups known then known else groups

let rec same_terminal left right = match left, right with
  | Literal literal, Literal other -> String.equal literal other
  | Literals literals, Literals others -> List.equal String.equal literals others
  | Class token_class, Class other -> token_class = other
  | Name_except excluded, Name_except other | Any_except excluded, Any_except other -> excluded == other
  | Attached terminal, Attached other | Detached terminal, Detached other -> same_terminal terminal other
  | (Literal _ | Literals _ | Class _ | Name_except _ | Any_except _ | Attached _ | Detached _), _ -> false

let same_symbol left right = match left, right with
  | Terminal terminal, Terminal other -> same_terminal terminal other
  | Nonterminal category, Nonterminal other -> String.equal category other
  | (Terminal _ | Nonterminal _), _ -> false

let same_production same_label (left : _ production) (right : _ production) =
  left == right
  || (String.equal left.name right.name && String.equal left.category right.category
      && same_label left.label right.label && List.equal same_symbol left.symbols right.symbols)

(** Rule numbers stay below 2²⁰ ({!item_key}): a grammar at most triples the
    productions it has with the holes of those it extends ({!extend}). *)
let maximum_productions = 1 lsl 18

(** Check the productions, and count their categories. *)
let validate productions =
  let names = Hashtbl.create 256 and categories = Hashtbl.create 64 in
  List.iteri (fun number (declaration : _ production) ->
      if declaration.name = "" || declaration.category = "" then invalid_arg "grammar: empty name";
      if number >= maximum_productions || List.compare_length_with declaration.symbols (1 lsl 10) >= 0 then invalid_arg "grammar: too large";
      if Hashtbl.mem names declaration.name then invalid_arg ("grammar: duplicate production " ^ declaration.name);
      Hashtbl.add names declaration.name ();
      Hashtbl.replace categories declaration.category ()) productions;
  List.iter (fun production -> List.iter (function
      | Nonterminal name when not (Hashtbl.mem categories name) -> invalid_arg ("grammar: undefined category " ^ name)
      | Terminal terminal -> (match unbound terminal with
          | Literal "" | Literals [] -> invalid_arg "grammar: empty terminal"
          | Literals literals when List.mem "" literals -> invalid_arg "grammar: empty terminal"
          | Literal _ | Literals _ | Class _ | Name_except _ | Any_except _ | Attached _ | Detached _ -> ())
      | Nonterminal _ -> ()) production.symbols) productions;
  Hashtbl.length categories

let blank = {
  tables = {numbers = Names.empty; rules = [||]; positions = [||]; literals = Names.empty; predictions = [||];
            corners = [||]; nullable = [||]; groups = 0};
  productions = [||]; named = Names.empty}

(** Each name of [names] not yet in [numbers] given the next number. *)
let number_names names numbers =
  let next = ref (Names.cardinal numbers) in
  List.fold_left (fun numbers name ->
      if Names.mem name numbers then numbers
      else (
        let number = !next in
        incr next;
        Names.add name number numbers)) numbers names

let extend ~same_label earlier productions =
  let count = List.length productions in
  let live = validate productions in
  (* The numbers of what the earlier grammars had and this one does not are
     never given again, so a grammar at the end of a long line of changes
     would be mostly holes: past twice its size it starts afresh. *)
  let earlier =
    if Array.length earlier.productions > 2 * count + 256 || Array.length earlier.tables.rules > 2 * live + 64 then blank
    else earlier in
  let before = earlier.tables in
  let numbers = number_names (List.map (fun (declaration : _ production) -> declaration.category) productions) before.numbers in
  let categories = Names.cardinal numbers in
  let next_rule = ref (Array.length earlier.productions) in
  (* Each production with its rule: those of the earlier grammar where it has
     the production already. *)
  let compiled = List.map (fun (declaration : _ production) ->
      match Names.find_opt declaration.name earlier.named with
      | Some rule when same_production same_label earlier.productions.(rule.number) declaration ->
          rule, earlier.productions.(rule.number)
      | Some _ | None ->
          let number = !next_rule in
          incr next_rule;
          {name = declaration.name; number; category = Names.find declaration.category numbers;
           body = Array.of_list (List.map (function
               | Terminal terminal -> Read (terminal, matcher terminal)
               | Nonterminal name -> Expect (Names.find name numbers)) declaration.symbols)}, declaration) productions in
  let positions = Array.make !next_rule (-1) in
  List.iteri (fun position ((rule : rule), _) -> positions.(rule.number) <- position) compiled;
  let by_number = match compiled with
    | [] -> [||]
    | (_, filler) :: _ ->
        let by_number = Array.make !next_rule filler in
        List.iter (fun ((rule : rule), production) -> by_number.(rule.number) <- production) compiled;
        by_number in
  let named =
    let named = List.fold_left (fun named ((rule : rule), _) -> Names.add rule.name rule named) earlier.named compiled in
    if Names.cardinal named = count then named
    else Names.filter (fun _ (rule : rule) -> positions.(rule.number) >= 0) named in
  let of_earlier part fallback category = if category < Array.length before.rules then part.(category) else fallback in
  let rules = Array.make categories [] in
  (* The categories in the order the productions first name them, last first. *)
  let appeared = ref [] in
  List.iter (fun ((rule : rule), _) ->
      if rules.(rule.category) = [] then appeared := rule.category :: !appeared;
      rules.(rule.category) <- rule :: rules.(rule.category)) compiled;
  Array.iteri (fun category own ->
      let known = of_earlier before.rules [] category in
      if same_rules own known then rules.(category) <- known) rules;
  let corners = Array.make categories [] in
  List.iter (fun category -> List.iter (fun rule ->
      if Array.length rule.body > 0 then
        match rule.body.(0) with
        | Expect corner -> corners.(corner) <- rule :: corners.(corner)
        | Read _ -> ()) rules.(category)) (List.rev !appeared);
  (* Each spelling a rule can begin with or read after its corner, numbered. *)
  let rec spellings found = function
    | Literal literal -> literal :: found
    | Literals literals -> List.rev_append literals found
    | Attached terminal | Detached terminal -> spellings found terminal
    | Class _ | Name_except _ | Any_except _ -> found in
  let literals = List.fold_left (fun literals ((rule : rule), _) ->
      if rule.number < Array.length earlier.productions then literals
      else number_names (Array.fold_left (fun found -> function
          | Read (terminal, _) -> spellings found terminal
          | Expect _ -> found) [] rule.body) literals) before.literals compiled in
  let nullable = nullable_categories rules in
  let groups = ref before.groups in
  (* What a category's prediction considers depends on its rules and on
     which of the corners they begin with are nullable. *)
  let same_corners = List.for_all (fun (rule : rule) ->
      Array.length rule.body = 0
      || match rule.body.(0) with
      | Expect corner -> nullable.(corner) = of_earlier before.nullable (not nullable.(corner)) corner
      | Read _ -> true) in
  let predictions = Array.mapi (fun category own ->
      if category < Array.length before.rules && own == before.rules.(category) && same_corners own
      then before.predictions.(category)
      else prediction_dispatch ~literals nullable own) rules in
  let corners = Array.mapi (fun category own ->
      corner_groups ~literals ~known:(of_earlier before.corners [] category) groups own) corners in
  {tables = {numbers; rules; positions; literals; predictions; corners; nullable; groups = !groups};
   productions = by_number; named}

let grammar productions = extend ~same_label:( == ) blank productions

(** A node spans token positions [first] to [last]; its source range is
    built only when a tree or a diagnostic needs it. *)
type node = { identity : int; first : int; last : int; shape : shape }

and shape =
  | Token of Lexer.token
  (* Alternatives are few, and most nodes never gain a second, so they are
     short lists rather than tables allocated for every item. A category's
     alternatives differ in their rules; a prefix's differ in where the last
     symbol begins, which fixes the node read there. *)
  | Category of { mutable alternatives : (rule * node) list }
  | Prefix of { empty : bool; mutable alternatives : split list }

(** A prefix extended by one symbol: the shorter prefix and the node read
    after it. *)
and split = { left : node; right : node }

(** Whether a literal is one of the spellings. *)
let rec spelled_any token = function
  | [] -> false
  | literal :: literals -> Lexer.spelled token literal || spelled_any token literals

(** Whether a split is already recorded after the shorter prefix [left]. *)
let rec splits_after left = function
  | [] -> false
  | split :: splits -> split.left == left || splits_after left splits

(** Whether a category's alternatives include one by [rule]. *)
let rec derived_by (rule : rule) = function
  | [] -> false
  | ((other : rule), _) :: alternatives -> other == rule || derived_by rule alternatives

(** The order in which expansion visits a prefix's splits: by the shorter
    prefix, then by the node after it. *)
let compare_splits one other =
  match Int.compare one.left.identity other.left.identity with
  | 0 -> Int.compare one.right.identity other.right.identity
  | order -> order

(** The order in which expansion visits a category's alternatives: that of
    their productions. *)
let compare_alternatives positions ((one : rule), _) ((other : rule), _) =
  Int.compare positions.(one.number) positions.(other.number)

type statistics = { states : int; nodes : int; edges : int }

type 'label forest = {
  root : node; statistics : statistics; locate : int -> int -> Source.range;
  productions : 'label production array; positions : int array;
}

let statistics forest = forest.statistics

(** An item of [rule] read up to [dot] from [origin], with the prefix it
    has read. A token touching the symbol before it is bound to an operand
    only where that symbol ends one, which depends on the reading:
    [origin_ends] is whether the token before [origin] ended an operand in
    the reading that predicted the item, and [ends] whether the token before
    the item's position does in the reading the item continues. Items that
    differ in them are distinct, so that a reading never continues with what
    only another allows. Both are [false] where no token touches a symbol
    before it, since nothing can then depend on them. *)
type item = { rule : rule; dot : int; origin : int; prefix : node; origin_ends : bool; ends : bool }

(** A step up a chain of completions: completing a symbol by the rule [by]
    from [from], whose body before its last symbol is the prefix [after],
    with the [origin_ends] of the item completing it. *)
type step = { by : rule; from : int; after : node; from_ends : bool }

(** The items of one chart position that wait for a category to complete
    there. *)
type waiters = { mutable waiting : item list }

(** A terminal at which some item was discarded, and the last position at
    which one was. *)
type discarded = { mutable at : int; terminal : terminal }

(** A corner group a completion passed over at [corner_at], with the rules
    of it the token there could not read, and whether it was passed where
    the token before ended an operand ([after_ends]), where it did not
    ([after_other]), or both. *)
type passed_corners = { mutable corner_at : int; passed_group : corner_group; mutable after_ends : bool;
                        mutable after_other : bool }

exception Rejected of Diagnostic.t

(** The most tokens one parse reads, which keeps the fields of an
    {!item_key} apart. *)
let maximum_tokens = 1 lsl 30

(** A flag as one bit of a key. *)
let bit flag = if flag then 1 else 0

(** One integer for a rule, a dot, an origin and the two context flags, so
    looking an item up allocates nothing. The grammar and input limits keep
    the fields apart. *)
let item_key rule dot origin ~origin_ends ~ends =
  (((((rule.number lsl 10) lor dot) lsl 2) lor (bit origin_ends lsl 1) lor bit ends) lsl 30) lor origin

let rec matches matcher (token : Lexer.token) = match matcher with
  | Exactly literal -> Lexer.spelled token literal
  | One_of literals -> spelled_any token literals
  | Of_class token_class ->
      (match token.kind, token_class with
       | Lexer.Name _, Name | Lexer.Type_variable _, Type_variable
       | Lexer.String _, String_literal | Lexer.Character _, Character_literal -> true
       | Lexer.Numeral text, Numeral -> text.[0] <> '0' && text <> "1"
       | (Lexer.Name _ | Lexer.Type_variable _ | Lexer.Numeral _ | Lexer.Symbol _ | Lexer.String _ | Lexer.Character _
         | Lexer.Heading_title _ | Lexer.ML_block _ | Lexer.Documentation _),
         (Name | Type_variable | String_literal | Character_literal | Numeral) -> false)
  | Name_outside excluded ->
      (match token.kind with
       | Lexer.Name name -> not (Words.mem name excluded)
       | Lexer.Type_variable _ | Lexer.Numeral _ | Lexer.Symbol _ | Lexer.String _ | Lexer.Character _
       | Lexer.Heading_title _ | Lexer.ML_block _ | Lexer.Documentation _ -> false)
  | Outside excluded -> not (Words.mem (Lexer.spelling token) excluded)
  | Bound (_, matcher) -> matches matcher token

(** A token as a {!dispatch} indexes it: the number of its spelling among the
    grammar's literals and the number of its class, each [-1] for none. *)
type indexed_token = { literal : int; token_class : int }

let indexed_token grammar (token : Lexer.token) =
  {literal = Option.value ~default:(-1) (Names.find_opt (Lexer.spelling token) grammar.literals);
   token_class = match token.kind with
     | Lexer.Name _ -> class_index Name
     | Lexer.Type_variable _ -> class_index Type_variable
     | Lexer.String _ -> class_index String_literal
     | Lexer.Character _ -> class_index Character_literal
     | Lexer.Numeral _ -> class_index Numeral
     | Lexer.Symbol _ | Lexer.Heading_title _ | Lexer.ML_block _ | Lexer.Documentation _ -> -1}

(** Whether [rule] comes before the head of [others], by [before]. *)
let earliest before rule others = match others with
  | [] -> true
  | other :: _ -> before rule other

(** Visit three lists, merged by [before]; no rule is in two of them. *)
let rec merged before visit literals classes always =
  match literals, classes, always with
  | [], [], [] -> ()
  | rule :: literals, _, _ when earliest before rule classes && earliest before rule always ->
      visit rule;
      merged before visit literals classes always
  | _, rule :: classes, _ when earliest before rule literals && earliest before rule always ->
      visit rule;
      merged before visit literals classes always
  | _, _, rule :: always -> visit rule; merged before visit literals classes always
  | _, _, [] -> Internal_error.violated "merged rule lists disagree on their order"

(** How a token meets the token before it: after a space or at the start,
    against a name, numeral, string, character or type variable, which always ends an
    operand, or against a symbol, which ends one only where the parse reads
    it so. *)
type contact = Apart | Against_operand | Against_symbol

let contact tokens index =
  if index = 0 then Apart
  else
    let (previous : Lexer.token) = tokens.(index - 1) and (token : Lexer.token) = tokens.(index) in
    if previous.range.stop <> token.range.start then Apart
    else match previous.kind with
      | Lexer.Name _ | Lexer.Numeral _ | Lexer.String _ | Lexer.Character _ | Lexer.Type_variable _ -> Against_operand
      | Lexer.Symbol _ | Lexer.Heading_title _ | Lexer.ML_block _ | Lexer.Documentation _ -> Against_symbol

(** Whether a terminal at [dot] closes its rule after another symbol, as
    [)] closes a group: a token read there ends an operand. *)
let closes rule dot = dot >= 1 && dot = Array.length rule.body - 1

(** What a terminal expects, as a reader would say it: a class by its name,
    and a literal quoted. A literal [Placed] is read only against the item
    before it ([true]), or only apart from an operand ([false]). *)
type expectation = Of_class of token_class | Any_token | End_of_input | Spelling of string
  | Placed of bool * string

let rec expectations = function
  | (Attached _ | Detached _) as bound ->
      let attached = (match bound with Attached _ -> true | _ -> false) [@warning "-4"] in
      List.map (function
          | Spelling spelling -> Placed (attached, spelling)
          | (Of_class _ | Any_token | End_of_input | Placed _) as expectation -> expectation) (expectations (unbound bound))
  | Literal literal -> [Spelling literal]
  | Literals literals -> List.map (fun literal -> Spelling literal) literals
  | Class token_class -> [Of_class token_class]
  | Name_except _ -> [Of_class Name]
  | Any_except _ -> [Any_token]

(** What an expectation that names no literal is called in a message. *)
let word = function
  | Of_class Name -> Some "an identifier"
  | Of_class Type_variable -> Some "a type variable"
  | Of_class String_literal -> Some "a string literal"
  | Of_class Character_literal -> Some "a character literal"
  | Of_class Numeral -> Some "a numeral"
  | Any_token -> Some "a token"
  | End_of_input -> Some "the end of the input"
  | Spelling _ | Placed _ -> None

type failure = { diagnostic : Diagnostic.t; expected_classes : token_class list }

(** The token classes among expectations a message states. *)
let expected_classes expectations =
  List.sort_uniq compare (List.filter_map (function
      | Of_class token_class -> Some token_class
      | Any_token | End_of_input | Spelling _ | Placed _ -> None) expectations)

let quoted = Syntax_error.quoted

let listing = Syntax_error.listing

(** The most spellings a message lists; any more are counted. *)
let listed_spellings = 6

let expected_message ~unlisted expectations token =
  let words = List.filter_map word expectations |> List.sort_uniq String.compare in
  let spellings = List.filter_map (function
      | (Spelling spelling | Placed (_, spelling)) when not (List.mem spelling unlisted) -> Some spelling
      | Spelling _ | Placed _ | Of_class _ | Any_token | End_of_input -> None)
      expectations |> List.sort_uniq String.compare in
  let all = words @ List.map quoted spellings in
  let expected = if all = [] then "nothing more" else listing all in
  (* A token spelled as a literal expected here, yet not read, was refused
     for where it stands; the message says so, since “expected “hash”,
     found “hash”” would not. *)
  let spelled = match token with
    | Some token -> List.exists (function
        | Spelling spelling -> Lexer.spelled token spelling
        | Placed _ | Of_class _ | Any_token | End_of_input -> false) expectations
    | None -> false in
  let placed attached = match token with
    | Some token when not spelled -> List.exists (function
        | Placed (wanted, spelling) -> wanted = attached && Lexer.spelled token spelling
        | Spelling _ | Of_class _ | Any_token | End_of_input -> false) expectations
    | Some _ | None -> false in
  let why = if placed true then ", which is read here only written against the item before it"
    else if placed false then ", which opens a construct here only apart from an operand before it"
    else "" in
  if List.length spellings <= listed_spellings then Syntax_error.expected ~expected ~found:token ^ why, None
  else
    let summary = words @ List.map quoted (List.filteri (fun index _ -> index < listed_spellings - 1) spellings)
                  @ [Printf.sprintf "one of %d other symbols" (List.length spellings - listed_spellings + 1)] in
    Syntax_error.expected ~expected:(listing summary) ~found:token ^ why, Some expected

let parse ?allowance ?(cancelled = fun () -> false) ?(unlisted = []) labelled ~start input tokens =
  let grammar = labelled.tables in
  let start_category = match Names.find_opt start grammar.numbers with
    | Some category when grammar.rules.(category) <> [] -> category
    | Some _ | None -> invalid_arg ("parser: undefined start category " ^ start) in
  let previous = ref input.Source.start in
  Array.iter (fun (token : Lexer.token) ->
      if token.range.source != input.source || token.range.start < !previous || token.range.stop > input.stop then
        invalid_arg "parser: tokens do not belong to this source range";
      previous := token.range.stop) tokens;
  let length = Array.length tokens in
  if length >= maximum_tokens then invalid_arg "parser: too many tokens";
  let indexed = Array.map (indexed_token grammar) tokens in
  let categories = Array.length grammar.rules in
  let position_of (rule : rule) = grammar.positions.(rule.number) in
  let position index = if index = length then input.stop else tokens.(index).range.start in
  let range first last =
    let stop = if first = last then position first else tokens.(last - 1).range.stop in
    Source.range input.source (position first) stop in
  let states = ref 0 and nodes = ref 0 and edges = ref 0 in
  (* A budget runs out over all the input read so far, which is what it
     was spent on. *)
  let allowance = match allowance with
    | Some allowance -> allowance
    | None -> Parse_allowance.for_tokens length in
  let build count position =
    incr count;
    if not (Parse_allowance.spend allowance) then
      raise (Rejected (Diagnostic.exhaustion ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing (range 0 position)
        (Parse_allowance.exhausted allowance))) in
  let count_node last = build nodes last in
  let node first last shape =
    count_node last;
    {identity = !nodes; first; last; shape} in
  let edge column = build edges column in
  (* A token touching a symbol before it is bound to an operand where the
     reading took that symbol as the last of a production after another, so
     that it ends an operand there. A symbol may open one construct and
     close another, as the bar of [|x|] does, so this is a matter of the
     reading, not of the spelling: the bracket after the closing bar of
     [|f|[s]] is left-bound, and the one after the opening bar of [|[a, b]|]
     is not. In [|x |[a, b]| |] the middle bar does both, in two readings,
     so each item carries whether the symbol before it ended an operand in
     its own ({!item}). A token read by the terminal before it in the same
     rule, as the [.] of a notation [e glued "." glued "hash"], is the item
     it is written against, so a glued literal touching it touches what it
     must. [touching] says where a token touches a symbol before it: only
     there can a reading's flag matter, and elsewhere it is [false], so
     that items differ in it only where they must. *)
  let touching = Array.init (length + 1) (fun index ->
      index < length && match contact tokens index with
      | Against_symbol -> true
      | Apart | Against_operand -> false) in
  let matches_at ?(after_terminal = false) ~ends matcher index =
    matches matcher tokens.(index)
    && match matcher with
    | Bound (attached, _) ->
        attached = (match contact tokens index with
            | Apart -> false
            | Against_operand -> true
            | Against_symbol -> after_terminal || ends)
    | Exactly _ | One_of _ | Of_class _ | Name_outside _ | Outside _ -> true in
  (* The terminal at [dot] of [rule] matching the token at [index], in a
     reading in which the token before it ended an operand if [ends]. *)
  let matches_in (rule : rule) dot ~ends matcher index =
    let after_terminal = dot > 0 && (match rule.body.(dot - 1) with Read _ -> true | Expect _ -> false) in
    matches_at ~after_terminal ~ends matcher index in
  (* Dead advanced items still locate syntax errors. Keep only the furthest
     discarded frontier, deduplicated by dotted production, so diagnostic
     storage is bounded by the grammar rather than input times grammar:
     each dotted production records the last position it was discarded at,
     and those discarded at the furthest are the frontier. *)
  let blocked_column = ref (-1) in
  let blocked_terminals = Int_table.create 16 in
  (* Corner groups a completion passed over, the rules of which the token
     there could not read: recording each such rule at once is the work
     the groups exist to avoid. *)
  let blocked_corners = Int_table.create 8 in
  let unclosed_origin = ref (-1) in
  let blocked_closings = Int_table.create 4 in
  let remember_blocked column rule dot origin =
    if column >= !blocked_column then (
      blocked_column := column;
      let key = (rule.number lsl 10) lor dot in
      let terminal = match rule.body.(dot) with Read (terminal, _) -> terminal | Expect _ -> assert false in
      (match Int_table.find_opt blocked_terminals key with
       | Some discarded -> discarded.at <- column
       | None -> Int_table.replace blocked_terminals key {at = column; terminal});
      let last = Array.length rule.body - 1 in
      if column = length && last >= 1 && dot = last then
        match rule.body.(0) with
        | Read (opening, _) when reads_literal opening ->
            if origin >= !unclosed_origin then (
              if origin > !unclosed_origin then (
                unclosed_origin := origin;
                Int_table.clear blocked_closings);
              Int_table.replace blocked_closings key terminal)
        | Read _ | Expect _ -> ()) in
  let remember_corners column ~ends group =
    if group.readers > 0 && column >= !blocked_column then (
      blocked_column := column;
      match Int_table.find_opt blocked_corners group.group with
      | Some blocked ->
          if blocked.corner_at <> column then (
            blocked.corner_at <- column;
            blocked.after_ends <- false;
            blocked.after_other <- false);
          if ends then blocked.after_ends <- true else blocked.after_other <- true
      | None ->
          Int_table.replace blocked_corners group.group
            {corner_at = column; passed_group = group; after_ends = ends; after_other = not ends}) in
  (* The chart. Every item is added at the position being processed or, when
     it reads that position's token, at the next, after the position is
     complete; so only the current position's items and symbols are ever
     looked up, and one table of each serves every position in turn. An item
     read past a token is new there: an item that a completion advances past
     the same position of the same rule follows a category, not a token. *)
  (* Each position's items in the order they are processed, for a position
     and the one before it: the items of the last position with any explain
     a syntax error. *)
  let agendas = [| Dynarray.create (); Dynarray.create () |] in
  let agenda column = agendas.(column land 1) in
  (* The categories predicted at the current position; and the last position
     with items, with the categories predicted there, for diagnostics. *)
  let predictions = ref [] in
  let frontier = ref 0 and frontier_predictions = ref [] in
  (* The items a completion advanced here, by {!item_key}, and the symbols
     completed here, by origin, category and the two flags of the items
     completing them ({!completed_key}). *)
  let advanced = Int_table.create 16 and completed = Int_table.create 16 in
  let completed_key origin category ~origin_ends ~ends =
    (((((origin * categories) + category) lsl 1) lor bit origin_ends) lsl 1) lor bit ends in
  (* Which items wait at each position for each category, by position,
     category and the items' own [ends], which is the [origin_ends] of what
     they wait for. *)
  let waiting = Int_table.create 16 in
  let waiting_key column category ~ends = (((column * categories) + category) lsl 1) lor bit ends in
  (* The position at which each category was last predicted, and every
     category predicted at every position, by category, position and
     whether the token before the position ended an operand in the readings
     that predicted it: a production predicted by its left corner is
     advanced where that corner completes, from the position it was
     predicted at. *)
  let predicted = Array.make (2 * categories) (-1) in
  let predicted_at = Int_table.create 16 in
  let predicted_key column category ~ends = (((column * categories) + category) lsl 1) lor bit ends in
  (* The empty prefix of the productions predicted at each position: one
     node, which nothing extends, though each item at it counts it as a
     node. *)
  let openings = Array.make (length + 1) None in
  let opening column = match openings.(column) with
    | Some shared -> shared
    | None ->
        let shared = node column column (Prefix {empty = true; alternatives = []}) in
        openings.(column) <- Some shared;
        shared in
  let create column rule dot origin ~origin_ends ~ends =
    build states column;
    let prefix =
      if dot > 0 then node origin column (Prefix {empty = false; alternatives = []})
      else (
        let shared = openings.(column) <> None in
        let prefix = opening column in
        if shared then count_node column;
        prefix) in
    let item = {rule; dot; origin; prefix; origin_ends; ends} in
    if dot < Array.length rule.body then (
      match rule.body.(dot) with
      | Read _ -> ()
      | Expect expected ->
          let key = waiting_key column expected ~ends in
          match Int_table.find_opt waiting key with
          | Some waiters -> waiters.waiting <- item :: waiters.waiting
          | None -> Int_table.replace waiting key {waiting = [item]});
    Dynarray.add_last (agenda column) item;
    item in
  (* Whether an item would wait at a terminal that cannot be read here; it
     is then discarded, though it still explains a syntax error. *)
  let blocked column rule dot ~ends =
    dot > 0 && dot < Array.length rule.body
    && match rule.body.(dot) with
    | Read (_, matcher) -> column = length || not (matches_in rule dot ~ends matcher column)
    | Expect _ -> false in
  let discard column rule dot origin =
    (* A completion can have many waiting parents; discarding them must
       still charge the caller's work/cancellation callback. *)
    if cancelled () then raise Control_exception.Cancelled;
    remember_blocked column rule dot origin in
  (* Add [split] to the prefix of [item] unless it splits there already. *)
  let extend column item split = match item.prefix.shape with
    | Prefix prefix ->
        if not (splits_after split.left prefix.alternatives) then (
          edge column;
          prefix.alternatives <- split :: prefix.alternatives)
    | Token _ | Category _ -> assert false in
  (* The item of [rule] at [dot] from [origin], with [prefix], advanced past
     a symbol completed here as [child], by items whose last token ended an
     operand if [ends]. *)
  let advance_from column rule dot origin ~origin_ends prefix child ~ends =
    let dot = dot + 1 in
    if blocked column rule dot ~ends then discard column rule dot origin
    else
      let key = item_key rule dot origin ~origin_ends ~ends in
      let next = match Int_table.find_opt advanced key with
        | Some next -> next
        | None ->
            let next = create column rule dot origin ~origin_ends ~ends in
            Int_table.replace advanced key next;
            next in
      extend column next {left = prefix; right = child} in
  let advance column item child ~ends =
    advance_from column item.rule item.dot item.origin ~origin_ends:item.origin_ends item.prefix child ~ends in
  (* [item] advanced past the token before [column], as [leaf]: the token
     ends an operand if the terminal reading it closes the rule after
     another symbol. *)
  let read column item leaf =
    let rule = item.rule and dot = item.dot + 1 in
    let ends = closes rule item.dot && touching.(column) in
    if blocked column rule dot ~ends then discard column rule dot item.origin
    else extend column (create column rule dot item.origin ~origin_ends:item.origin_ends ~ends)
        {left = item.prefix; right = leaf} in
  (* The rules of [dispatch] the token at [column] could read, in their
     order, the first of [before] the other, given to [visit]. *)
  let visit_dispatch before column dispatch visit =
    if column = length then List.iter visit dispatch.always
    else
      let token = indexed.(column) in
      let literals = if token.literal < 0 then [] else
          Option.value ~default:[] (Int_table.find_opt dispatch.by_literal token.literal)
      and classes = if token.token_class < 0 then [] else dispatch.by_class.(token.token_class) in
      merged before visit literals classes dispatch.always in
  (* A production beginning with a terminal can only succeed at a matching
     token. One beginning with a category predicts that category, and is
     advanced past it wherever it completes from here: here already, if it
     is nullable and complete, and otherwise as {!process} completes it.
     [ends] is whether the token before [column] ended an operand in the
     readings predicting the production; what completes here from here has
     read no token, so it carries the same flag at both ends. *)
  let rec start column ~ends (rule : rule) =
    if cancelled () then raise Control_exception.Cancelled;
    if Array.length rule.body = 0 then ignore (create column rule 0 column ~origin_ends:ends ~ends)
    else match rule.body.(0) with
      | Expect corner ->
          predict column corner ~ends;
          (match Int_table.find_opt completed (completed_key column corner ~origin_ends:ends ~ends) with
           | Some child -> advance_from column rule 0 column ~origin_ends:ends (opening column) child ~ends
           | None -> ())
      | Read (_, matcher) when column = length || not (matches_at ~ends matcher column) -> ()
      | Read _ -> ignore (create column rule 0 column ~origin_ends:ends ~ends)
  and predict column category ~ends =
    let slot = (2 * category) + bit ends in
    if predicted.(slot) <> column then (
      predicted.(slot) <- column;
      Int_table.replace predicted_at (predicted_key column category ~ends) ();
      if predicted.(slot lxor 1) <> column then predictions := category :: !predictions;
      visit_dispatch (fun (rule : rule) (other : rule) -> position_of rule > position_of other) column
        grammar.predictions.(category) (start column ~ends)) in
  (* The productions predicted at [origin] whose left corner [category] has
     completed here as [symbol], advanced past it. *)
  let rec advance_corners column origin ~origin_ends symbol ~ends = function
    | [] -> ()
    | group :: groups ->
        if cancelled () then raise Control_exception.Cancelled;
        if Int_table.mem predicted_at (predicted_key origin group.parent ~ends:origin_ends) then (
          remember_corners column ~ends group;
          visit_dispatch (fun (rule : rule) (other : rule) -> position_of rule < position_of other) column group.following
            (fun rule -> advance_from column rule 0 origin ~origin_ends (opening origin) symbol ~ends));
        advance_corners column origin ~origin_ends symbol ~ends groups in
  let rec advance_all column symbol ~ends = function
    | [] -> ()
    | candidate :: candidates -> advance column candidate symbol ~ends; advance_all column symbol ~ends candidates in
  (* A right-recursive chain, such as a conjunction of many operands, has
     every suffix complete at each operand, though only the longest is ever
     read. Building each suffix where it completes costs work quadratic in
     the chain's length. So, as in Leo's refinement of Earley's parser, a
     completion that can be advanced in only one way, to complete another
     symbol, is passed straight up the chain of such completions to its
     top: the first step whose completion is not deterministic. The top is
     advanced past a node of the category it waits for, whose derivations
     through the chain are deferred, and built only if that node is part of
     the forest read ({!complete_chains}).

     A completion from [origin] is deterministic when one item waits for its
     category there, which the category ends, and no rule a left corner
     predicted there extends it by could read the token after it; or when
     no item waits for it and the one rule a corner predicted there could
     extend it by is that category alone, as a precedence level passes to
     the next. A corner whose rules cannot read the token is still
     remembered as passed, for the diagnostic it would give. Every step of
     a chain completes with the [ends] of its lowest completion, which no
     step depends on. *)
  let classes = List.length token_classes + 1 in
  let token_key column =
    if column = length then 0
    else let token = indexed.(column) in 1 + (token.literal + 1) * classes + token.token_class + 1 in
  let token_keys = (Names.cardinal grammar.literals + 1) * classes + 1 in
  let step column origin ~origin_ends category =
    let extending = List.filter (fun group -> Int_table.mem predicted_at (predicted_key origin group.parent ~ends:origin_ends))
        grammar.corners.(category) in
    let readers = ref [] in
    List.iter (fun group ->
        visit_dispatch (fun _ _ -> true) column group.following (fun rule -> readers := rule :: !readers)) extending;
    let passed = List.filter (fun group -> group.readers > 0) extending in
    match Int_table.find_opt waiting (waiting_key origin category ~ends:origin_ends), !readers with
    | Some {waiting = [waiter]}, [] when waiter.dot = Array.length waiter.rule.body - 1 ->
        Some ({by = waiter.rule; from = waiter.origin; after = waiter.prefix; from_ends = waiter.origin_ends}, passed)
    | None, [rule] when Array.length rule.body = 1 ->
        Some ({by = rule; from = origin; after = opening origin; from_ends = origin_ends}, passed)
    | (Some _ | None), _ -> None in
  (* The steps up from a category completed from [origin] before the token
     at [column], the lowest first, each completing the symbol the next one
     reads, with the corners passed on the way: no steps unless the
     completion is deterministic there. A chain depends only on positions
     already processed and the token's spelling and class, so each is
     remembered by those; one that comes back to where it began is cut. *)
  let chains = Int_table.create 16 in
  let chain column origin ~origin_ends category =
    let token = token_key column in
    let rec climb origin origin_ends category below =
      let key = (predicted_key origin category ~ends:origin_ends * token_keys) + token in
      match Int_table.find_opt chains key with
      | Some known -> remember known below
      | None ->
          match step column origin ~origin_ends category with
          | None -> remember ([], []) below
          | Some (next, passed) ->
              Int_table.replace chains key ([], []);
              climb next.from next.from_ends next.by.category ((key, next, passed) :: below)
    and remember ((steps, corners) as above) = function
      | [] -> above
      | (key, next, passed) :: below ->
          let corners = List.fold_left (fun corners group ->
              if List.exists (fun other -> other.group = group.group) corners then corners else group :: corners)
              corners passed in
          let known = (next :: steps, corners) in
          Int_table.replace chains key known;
          remember known below in
    climb origin origin_ends category [] in
  (* The nodes whose derivations through a chain are deferred, by identity:
     each node's {!completed_key} and [ends], and the lowest node completed
     in each chain it tops, with its own key, and the chain. *)
  let deferred = Int_table.create 16 in
  let defer top key ~ends bottom_key bottom chain =
    let chains = match Int_table.find_opt deferred top.identity with Some (_, _, chains) -> chains | None -> [] in
    Int_table.replace deferred top.identity (key, ends, (bottom_key, bottom, chain) :: chains) in
  (* [symbol], completed here as [bottom_key] by items whose last token
     ended an operand if [ends], passed to the top of its [chain] of two or
     more steps. *)
  let shortcut column bottom_key symbol ~ends (chain, passed) =
    List.iter (remember_corners column ~ends) passed;
    let rec ends_of = function
      | [penultimate; top] -> penultimate, top
      | _ :: above -> ends_of above
      | [] -> Internal_error.violated "a chain shortcut has fewer than two steps" in
    let penultimate, top = ends_of chain in
    let key = completed_key penultimate.from penultimate.by.category ~origin_ends:penultimate.from_ends ~ends in
    match Int_table.find_opt completed key with
    | Some completion -> defer completion key ~ends bottom_key symbol chain
    | None ->
        let completion = node penultimate.from column (Category {alternatives = []}) in
        Int_table.replace completed key completion;
        defer completion key ~ends bottom_key symbol chain;
        advance_from column top.by (Array.length top.by.body - 1) top.from ~origin_ends:top.from_ends top.after completion
          ~ends in
  (* Process the position [column], and return the last position processed. *)
  let rec process column =
    (* The items that read this column's token, advanced past it once the
       column is complete and every reading of the token is known. *)
    let scanned = ref [] in
    let next = ref 0 and items = agenda column in
    while !next < Dynarray.length items do
      if cancelled () then raise Control_exception.Cancelled;
      let item = Dynarray.get items !next in
      incr next;
      if item.dot = Array.length item.rule.body then (
        let key = completed_key item.origin item.rule.category ~origin_ends:item.origin_ends ~ends:item.ends in
        match Int_table.find_opt completed key with
        | Some symbol -> (match symbol.shape with
            | Category category ->
                if not (derived_by item.rule category.alternatives) then (
                  edge column;
                  category.alternatives <- (item.rule, item.prefix) :: category.alternatives)
            | Token _ | Prefix _ -> assert false)
        | None ->
            let symbol = node item.origin column (Category {alternatives = [(item.rule, item.prefix)]}) in
            edge column;
            Int_table.replace completed key symbol;
            match if item.origin < column then chain column item.origin ~origin_ends:item.origin_ends item.rule.category
              else ([], []) with
            | (_ :: _ :: _, _) as chain -> shortcut column key symbol ~ends:item.ends chain
            | ([] | [_]), _ ->
                (* Snapshot waiters: nullable completion may add new items to
                   this same column. Their prediction step sees the completed
                   symbol. *)
                (match Int_table.find_opt waiting (waiting_key item.origin item.rule.category ~ends:item.origin_ends) with
                 | Some waiters -> advance_all column symbol ~ends:item.ends waiters.waiting
                 | None -> ());
                advance_corners column item.origin ~origin_ends:item.origin_ends symbol ~ends:item.ends
                  grammar.corners.(item.rule.category))
      else
        match item.rule.body.(item.dot) with
        | Expect expected ->
            predict column expected ~ends:item.ends;
            (match Int_table.find_opt completed (completed_key column expected ~origin_ends:item.ends ~ends:item.ends) with
             | Some child -> advance column item child ~ends:item.ends
             | None -> ())
        | Read (_, matcher) when column < length && matches_in item.rule item.dot ~ends:item.ends matcher column ->
            scanned := item :: !scanned
        | Read _ -> ()
    done;
    if Dynarray.length items > 0 || column = 0 then (frontier := column; frontier_predictions := !predictions);
    if !scanned = [] then column
    else (
      Dynarray.clear (agenda (column + 1));
      predictions := [];
      Int_table.clear advanced;
      Int_table.clear completed;
      let leaf = node column (column + 1) (Token tokens.(column)) in
      List.iter (fun item -> read (column + 1) item leaf) (List.rev !scanned);
      process (column + 1)) in
  (* Build the deferred derivations of every node the forest from [root]
     reaches: each chain's nodes from its lowest completion up to the node
     that tops it, shared where chains meet, as the completions passed over
     would have built them. *)
  let complete_chains root =
    let visited = Int_table.create 64 and pending = Stack.create () in
    let visit node = if not (Int_table.mem visited node.identity) then Stack.push node pending in
    let visit_split split = visit split.left; visit split.right in
    (* [parent] derived by [next]'s rule past [child]: the prefix of the
       completed item extended as taking [next] would have. *)
    let derive parent (next : step) child =
      if cancelled () then raise Control_exception.Cancelled;
      let last = parent.last and split = {left = next.after; right = child} in
      match parent.shape with
      | Category category ->
          (match List.find_opt (fun ((rule : rule), _) -> rule == next.by) category.alternatives with
           | Some (_, {shape = Prefix prefix; _}) ->
               if not (splits_after next.after prefix.alternatives) then (
                 edge last;
                 prefix.alternatives <- split :: prefix.alternatives;
                 visit_split split)
           | Some (_, {shape = Token _ | Category _; _}) -> Internal_error.violated "a category's alternative is not a prefix"
           | None ->
               build states last;
               let prefix = node next.from last (Prefix {empty = false; alternatives = [split]}) in
               edge last;
               edge last;
               category.alternatives <- (next.by, prefix) :: category.alternatives;
               visit prefix)
      | Token _ | Prefix _ -> Internal_error.violated "a chain completes a node that is no category" in
    let complete top =
      match Int_table.find_opt deferred top.identity with
      | None -> ()
      | Some (top_key, ends, chains) ->
          Int_table.remove deferred top.identity;
          let levels = Int_table.create 16 in
          Int_table.replace levels top_key top;
          List.iter (fun (bottom_key, bottom, _) -> Int_table.replace levels bottom_key bottom) chains;
          List.iter (fun (_, bottom, chain) ->
              let rec climb child = function
                | [] | [_] -> ()
                | next :: above ->
                    let key = completed_key next.from next.by.category ~origin_ends:next.from_ends ~ends in
                    let parent = match Int_table.find_opt levels key with
                      | Some parent -> parent
                      | None ->
                          let parent = node next.from top.last (Category {alternatives = []}) in
                          Int_table.replace levels key parent;
                          parent in
                    derive parent next child;
                    climb parent above in
              climb bottom chain) chains in
    visit root;
    while not (Stack.is_empty pending) do
      let next = Stack.pop pending in
      if not (Int_table.mem visited next.identity) then (
        Int_table.replace visited next.identity ();
        match next.shape with
        | Token _ -> ()
        | Category category ->
            complete next;
            List.iter (fun (_, prefix) -> visit prefix) category.alternatives
        | Prefix prefix -> List.iter visit_split prefix.alternatives)
    done in
  try
    predict 0 start_category ~ends:false;
    let last = process 0 in
    match if last = length then Int_table.find_opt completed (completed_key 0 start_category ~origin_ends:false ~ends:false)
      else None with
    | Some root ->
        if Int_table.length deferred > 0 then complete_chains root;
        Ok {root; statistics = {states = !states; nodes = !nodes; edges = !edges}; locate = range;
            productions = labelled.productions; positions = grammar.positions}
    | None ->
        let frontier_column = !frontier in
        let frontier_items = Dynarray.to_list (agenda frontier_column) in
        let farthest = max frontier_column !blocked_column in
        let items, predictions = if farthest = frontier_column then frontier_items, !frontier_predictions else [], [] in
        (* Skipped first terminals still explain a failed prediction. Recover
           them only at the error column, from requested categories, rather
           than retaining every unusable production at every input token. *)
        let predicted = List.fold_left (fun acc category ->
            List.fold_left (fun acc rule ->
                if cancelled () then raise Control_exception.Cancelled;
                if Array.length rule.body = 0 then acc
                else match rule.body.(0) with
                  | Read (terminal, _) -> expectations terminal @ acc
                  | Expect _ -> acc)
              acc grammar.rules.(category))
            [] predictions in
        let predicted = if farthest = !blocked_column then
            (* A rule is passed where some reading that passed its group
               could not read the token after the corner. *)
            let passed ~after_ends ~after_other (rule : rule) acc =
              match rule.body.(1) with
              | Read (terminal, matcher)
                when not (farthest < length && (not after_ends || matches_in rule 1 ~ends:true matcher farthest)
                          && (not after_other || matches_in rule 1 ~ends:false matcher farthest)) ->
                  expectations terminal @ acc
              | Read _ | Expect _ -> acc in
            let passed_corner acc blocked = List.fold_left (fun acc (rule : rule) ->
                if cancelled () then raise Control_exception.Cancelled;
                if Array.length rule.body > 1 then
                  passed ~after_ends:blocked.after_ends ~after_other:blocked.after_other rule acc
                else acc) acc blocked.passed_group.members in
            Int_table.fold (fun _ discarded acc ->
                if discarded.at = farthest then expectations discarded.terminal @ acc else acc) blocked_terminals predicted
            |> Int_table.fold (fun _ blocked acc ->
                if blocked.corner_at = farthest then passed_corner acc blocked else acc) blocked_corners
          else predicted in
        let expected = List.fold_left (fun acc item ->
            if item.dot < Array.length item.rule.body then
              match item.rule.body.(item.dot) with Read (terminal, _) -> expectations terminal @ acc | Expect _ -> acc
            else if item.origin = 0 && item.rule.category = start_category then End_of_input :: acc else acc)
            predicted items in
        let token = if farthest = length then None else Some tokens.(farthest) in
        let primary = match token with None -> range length length | Some token -> token.range in
        let message, full = expected_message ~unlisted expected token in
        let diagnostic = Diagnostic.error ~code:Diagnostic.Parse_expected ~phase:Diagnostic.Parsing primary message in
        let diagnostic = match full with
          | None -> diagnostic
          | Some full -> {diagnostic with details = [Diagnostic.Explanation ("Expected any of: " ^ full ^ ".")]} in
        (* At the end of the input, a construct that opened with a literal
           and wants only its closing literal is unclosed. The innermost is
           named at its opening, with the closings it could take, since
           brackets a notation spells need not pair for any earlier pass to
           have caught it. *)
        let final_items = if frontier_column = length then frontier_items else [] in
        let unclosed = if token <> None then [] else
            List.fold_left (fun acc item ->
                let last = Array.length item.rule.body - 1 in
                if last < 1 || item.dot <> last then acc
                else match item.rule.body.(0), item.rule.body.(last) with
                  | Read (opening, _), Read (closing, _) when reads_literal opening -> (item.origin, closing) :: acc
                  | (Read _ | Expect _), (Read _ | Expect _) -> acc)
              (Int_table.fold (fun _ closing acc -> (!unclosed_origin, closing) :: acc) blocked_closings []) final_items in
        Error (match List.fold_left (fun innermost (origin, _) -> max innermost origin) (-1) unclosed with
            | -1 -> {diagnostic; expected_classes = expected_classes expected}
            | origin ->
                let closings = List.concat_map (fun (other, closing) -> if other = origin then expectations closing else [])
                    unclosed in
                let expected, _ = expected_message ~unlisted closings None in
                let opening = tokens.(origin) in
                {diagnostic =
                   {diagnostic with
                    primary = opening.range;
                    message = Printf.sprintf "unclosed %s: %s" (quoted (Lexer.spelling opening)) expected;
                    related = [{Diagnostic.range = primary; message = "the input ends here"}]};
                 expected_classes = expected_classes closings})
  with Rejected diagnostic -> Error {diagnostic; expected_classes = []}

type 'label tree =
  | Leaf of Lexer.token
  | Branch of { production : 'label production; range : Source.range; children : 'label tree list }

type 'label packed =
  | Lexeme of Lexer.token
  | Packed of { identity : int; range : Source.range; derivations : 'label derivation list }

and 'label derivation = { production : 'label production; children : 'label packed list }

(** Every derivation of [root]'s subforest, each node once, in the order
    {!trees} enumerates them: by production, then by how the production's
    body splits the node's tokens. Each derivation charges one unit of
    [max_work]. *)
(* The nodes being built are frames of an explicit stack rather than of
   OCaml's, so that a forest as deep as a long chain of right-open notation
   packs within [max_work] alone. A frame waits for one value at a time:
   the bodies of an alternative's prefix, or the child after a split and
   then the bodies of its shorter prefix. *)
type 'label frame =
  | Deriving of { node : node; mutable alternatives : (rule * node) list; mutable derived : 'label derivation list list }
  | Reading of { prefix : node; empty : bool; mutable splits : split list; mutable child : 'label packed option;
                 mutable extended : 'label packed list list list }

(** A value handed back to the frame waiting for it, or [Waiting] while a
    frame pushed to make it has yet to. *)
type 'label value = Symbol of 'label packed | Bodies of 'label packed list list | Waiting

let pack ~max_work forest root =
  (* Each symbol's packed node once it is built, and [None] while it is
     being built; each prefix's bodies, each last child first, so that the
     bodies of longer prefixes share those of shorter ones. *)
  let nodes = Int_table.create 16 and splits = Int_table.create 16 in
  let work = ref 0 in
  let range node = forest.locate node.first node.last in
  let reject code node message =
    raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Parsing (range node) message)) in
  let charge node =
    incr work;
    if !work > max_work then
      reject Diagnostic.Parse_resource node (Printf.sprintf "the parse forest has more than %d derivations in all, the most the parser reads" max_work) in
  let rec name node production = function
    | [] -> []
    | children :: bodies ->
        charge node;
        let derivation = {production; children = List.rev children} in
        derivation :: name node production bodies in
  let rec prepend prefix child = function
    | [] -> []
    | body :: bodies ->
        charge prefix;
        let extended = child :: body in
        extended :: prepend prefix child bodies in
  let frames = Stack.create () in
  (* Lists made in order, joined: most are one list, kept as it is. *)
  let joined = function [only] -> only | lists -> List.concat (List.rev lists) in
  let packed node derived =
    let packed = Packed {identity = node.identity; range = range node; derivations = joined derived} in
    Int_table.replace nodes node.identity (Some packed);
    Symbol packed in
  let bodies prefix extended empty =
    let extended = joined extended in
    let bodies = if empty then [] :: extended else extended in
    Int_table.replace splits prefix.identity bodies;
    Bodies bodies in
  (* The packed node of a symbol, if it is already known; otherwise a frame
     to build it is pushed. *)
  let symbol node = match node.shape with
    | Token token -> Symbol (Lexeme token)
    | Category category ->
        (match Int_table.find_opt nodes node.identity with
         | Some (Some packed) -> Symbol packed
         | Some None -> reject Diagnostic.Parse_cyclic node "grammar admits a cyclic derivation"
         | None ->
             Int_table.replace nodes node.identity None;
             match List.sort (compare_alternatives forest.positions) category.alternatives with
             | [] -> packed node []
             | alternatives -> Stack.push (Deriving {node; alternatives; derived = []}) frames; Waiting)
    | Prefix _ -> Internal_error.violated "a packed forest symbol is a body prefix" in
  (* The bodies of a prefix, if they are already known; otherwise a frame
     to read them is pushed. *)
  let prefix_bodies prefix = match Int_table.find_opt splits prefix.identity with
    | Some known -> Bodies known
    | None -> match prefix.shape with
      | Prefix shape ->
          (match List.sort compare_splits shape.alternatives with
           | [] -> bodies prefix [] shape.empty
           | splits -> Stack.push (Reading {prefix; empty = shape.empty; splits; child = None; extended = []}) frames; Waiting)
      | Token _ | Category _ -> Internal_error.violated "a body prefix is a forest symbol" in
  (* What the frame on top waits for next. *)
  let request () = match Stack.top frames with
    | Deriving {alternatives = (_, prefix) :: _; _} -> prefix_bodies prefix
    | Reading {splits = split :: _; child = None; _} -> symbol split.right
    | Reading {splits = split :: _; child = Some _; _} -> prefix_bodies split.left
    | Deriving {alternatives = []; _} | Reading {splits = []; _} -> Internal_error.violated "a finished frame waits" in
  (* The frame on top given what it waited for: the value it then makes,
     its own frame done, or [Waiting] while it waits again. *)
  let receive value = match Stack.top frames, value with
    | Deriving frame, Bodies known ->
        (match frame.alternatives with
         | ((rule : rule), _) :: alternatives ->
             frame.derived <- name frame.node forest.productions.(rule.number) known :: frame.derived;
             frame.alternatives <- alternatives;
             (match alternatives with
              | [] -> ignore (Stack.pop frames); packed frame.node frame.derived
              | _ :: _ -> Waiting)
         | [] -> Internal_error.violated "a finished frame waits")
    | Reading ({child = None; _} as frame), Symbol child -> frame.child <- Some child; Waiting
    | Reading frame, Bodies known ->
        (match frame.splits, frame.child with
         | _ :: splits, Some child ->
             frame.extended <- prepend frame.prefix child known :: frame.extended;
             frame.splits <- splits;
             frame.child <- None;
             (match splits with
              | [] -> ignore (Stack.pop frames); bodies frame.prefix frame.extended frame.empty
              | _ :: _ -> Waiting)
         | [], (Some _ | None) | _ :: _, None -> Internal_error.violated "a finished frame waits")
    | (Deriving _ | Reading _), (Symbol _ | Waiting) ->
        Internal_error.violated "a frame given what it does not wait for" in
  let rec run = function
    | Waiting -> run (request ())
    | (Symbol _ | Bodies _) as value when Stack.is_empty frames -> value
    | (Symbol _ | Bodies _) as value -> run (receive value) in
  (* A symbol packs as a node; a body prefix, which no production names,
     as the bodies it begins. *)
  run (match root.shape with
      | Prefix _ -> prefix_bodies root
      | Token _ | Category _ -> symbol root)

let derivations ?(max_work = 100_000) forest =
  if max_work < 1 then invalid_arg "parser: invalid expansion limit";
  match pack ~max_work forest forest.root with
  | Symbol packed -> Ok packed
  | Bodies _ | Waiting -> Internal_error.violated "a forest's root packed as bodies"
  | exception Rejected diagnostic -> Error diagnostic

let packed_range = function
  | Lexeme token -> token.Lexer.range
  | Packed {range; _} -> range

(** Whether some of [bodies], each the children of one reading, split their
    tokens differently, or some node beneath them splits its own among its
    children in more than one way: whether parentheses can tell the
    readings apart. *)
let bodies_differ bodies =
  let seen = Hashtbl.create 32 in
  let span children = List.map (fun child -> let range = packed_range child in range.Source.start, range.stop) children in
  let rec differ bodies =
    (match List.sort_uniq compare (List.map span bodies) with
     | _ :: _ :: _ -> true
     | _ -> false)
    || List.exists (List.exists visit) bodies
  and visit = function
    | Lexeme _ -> false
    | Packed {identity; derivations; _} ->
        not (Hashtbl.mem seen identity) && (
          Hashtbl.add seen identity ();
          differ (List.map (fun derivation -> derivation.children) derivations)) in
  differ bodies

let groupings_differ packed = bodies_differ [[packed]]


let trees ?(max_trees = 256) ?(max_work = 100_000) ?(max_depth = 512) forest =
  if max_trees < 1 || max_work < 1 || max_depth < 1 then invalid_arg "parser: invalid expansion limit";
  let memo = Int_table.create 16 in
  let active = Int_table.create 16 in
  let work = ref 0 in
  let range node = forest.locate node.first node.last in
  let reject code node message =
    raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Parsing (range node) message)) in
  (* [depth] counts the branches enclosing a node: a rule's prefix nodes
     belong to its branch, and each of its symbols is one level deeper. *)
  let rec expand depth node =
    if depth > max_depth then reject Diagnostic.Parse_resource node (Printf.sprintf "the parse tree nests more than %d deep, the most the parser reads" max_depth);
    if Int_table.mem active node.identity then reject Diagnostic.Parse_cyclic node "grammar admits a cyclic derivation";
    match Int_table.find_opt memo node.identity with
    | Some result -> result
    | None ->
        Int_table.replace active node.identity ();
        let count = ref 0 in
        let results = ref [] in
        let emit value =
          incr count;
          incr work;
          if !count > max_trees then (
            (* The productions competing for the node are what to name. *)
            let productions = match node.shape with
              | Category category -> List.sort_uniq String.compare
                  (List.map (fun ((rule : rule), _) -> rule.name) category.alternatives)
              | Token _ | Prefix _ -> [] in
            (* Parentheses are suggested only where they tell readings
               apart, not where one spelling has several meanings. *)
            let bracketing = match pack ~max_work forest node with
              | Symbol packed -> groupings_differ packed
              | Bodies bodies -> bodies_differ bodies
              | Waiting -> Internal_error.violated "a node packed as waiting"
              | exception Rejected _ -> false in
            reject Diagnostic.Parse_ambiguity node (Printf.sprintf "more than %d parse alternatives%s%s" max_trees
              (match productions with
               | [] | [_] -> ""
               | several -> ", reading through " ^ listing (List.map quoted several))
              (if bracketing then "; add parentheses" else "")));
          if !work > max_work then reject Diagnostic.Parse_resource node (Printf.sprintf "the parse forest expands to more than %d trees in all, the most the parser reads" max_work);
          results := value :: !results in
        (match node.shape with
         | Token token -> emit [Leaf token]
         | Prefix prefix ->
             if prefix.empty then emit [];
             prefix.alternatives
             |> List.sort compare_splits
             |> List.iter (fun {left; right} ->
                 let prefixes = expand depth left and children = expand (depth + 1) right in
                 List.iter (fun prefix -> List.iter (fun child -> emit (prefix @ child)) children) prefixes)
         | Category category ->
             category.alternatives
             |> List.sort (compare_alternatives forest.positions)
             |> List.iter (fun ((rule : rule), prefix) ->
                 expand depth prefix |> List.iter (fun children ->
                     emit [Branch {production = forest.productions.(rule.number); range = range node; children}])));
        let result = List.rev !results in
        Int_table.remove active node.identity;
        Int_table.replace memo node.identity result;
        result in
  try Ok (List.map (function [tree] -> tree | _ -> assert false) (expand 0 forest.root))
  with Rejected diagnostic -> Error diagnostic

let rec divergence left right = match left, right with
  | Leaf _, Leaf _ -> None
  | Branch left, Branch right when left.production == right.production
                                && List.length left.children = List.length right.children ->
      List.find_map (fun (left, right) -> divergence left right) (List.combine left.children right.children)
  | Branch left, Branch right -> Some (left.range, left.production.name, right.production.name)
  | Branch {range; production; _}, Leaf token | Leaf token, Branch {range; production; _} ->
      Some (range, production.name, Lexer.spelling token)
