[@@@warning "+4"]

(** The language lexer owns token boundaries, including Unicode and embedded ML.
    Recovery exposes only tokens completed before a lexical error. *)
open Graded

type token_type = Keyword | Type | Variable | String | Comment | Function | Enum_member | Operator | Decorator

(* The protocol's legend order; a token's type is its index here. *)
let token_types = [Keyword; Type; Variable; String; Comment; Function; Enum_member; Operator; Decorator]

let token_type_name = function
  | Keyword -> "keyword" | Type -> "type" | Variable -> "variable" | String -> "string" | Comment -> "comment"
  | Function -> "function" | Enum_member -> "enumMember" | Operator -> "operator" | Decorator -> "decorator"

open Graded_wire.Json

let legend = Object ["tokenTypes", Array (List.map (fun kind -> String (token_type_name kind)) token_types);
                     "tokenModifiers", Array []]

let token_type_index kind =
  let rec find index = function
    | [] -> assert false
    | candidate :: rest -> if candidate = kind then index else find (index + 1) rest in
  find 0 token_types

(* Folding is driven by a stream of structural events, so the parsed commands
   and the lexical recovery of an unparsed tail nest by one set of rules. *)
type event =
  | Content of int * int  (** A command spanning these lines; it folds when multiline. *)
  | Heading of int * int  (** A heading's level and line. *)
  | Open of int  (** A [locale], [context] or [namespace] block opening on this line. *)
  | Close of int  (** The [end] of the innermost block, on this line. *)

type frame = { opened : int option; mutable headings : (int * int) list }

let fold events =
  let ranges = ref [] in
  let add first last = if last > first then ranges := (first, last) :: !ranges in
  let last_content = ref 0 in
  let frames = ref [{opened = None; headings = []}] in
  (* A heading ends with the last content before the next heading of its level
     or higher, or before the end of the block that contains it. *)
  let close_headings frame level =
    let closing, open_ = List.partition (fun (depth, _) -> depth >= level) frame.headings in
    List.iter (fun (_, first) -> add first !last_content) closing;
    frame.headings <- open_ in
  List.iter (function
      | Content (first, last) -> add first last; last_content := max !last_content last
      | Heading (level, line) ->
          let frame = List.hd !frames in
          close_headings frame level;
          frame.headings <- (level, line) :: frame.headings;
          last_content := line
      | Open line -> frames := {opened = Some line; headings = []} :: !frames; last_content := line
      | Close line ->
          (match !frames with
           | ({opened = Some first; _} as frame) :: rest ->
               close_headings frame 0; frames := rest; add first line; last_content := line
           | _ -> ())) events;
  List.iter (fun frame ->
      close_headings frame 0;
      Option.iter (fun first -> add first !last_content) frame.opened) !frames;
  !ranges

(* Lexical recovery for text the command parser could not reach. Proof depth
   and [where]/[end] pairing keep proof-local commands and bundle bodies from
   being read as theory structure. *)
let recover line tokens =
  let events = ref [] in
  let emit event = events := event :: !events in
  let pending = ref None and last_stop = ref 0 in
  let close_pending () = Option.iter (fun (first, _) -> emit (Content (line first, line !last_stop))) !pending; pending := None in
  let depth = ref 0 and proofs = ref 0 and continued = ref false in
  (* Scoped where blocks retain their matching end, unlike equations. *)
  let begins = ref [] in
  Array.iter (fun token ->
      let word = Lexer.spelling token in
      (* Only a name that does not continue a path counts. *)
      let[@warning "-4"] name = match token.Lexer.kind with Name _ -> not !continued | _ -> false in
      let top = !depth = 0 && !proofs = 0 && name in
      (if name && word = "proof" then incr proofs
       else if name && word = "qed" then proofs := max 0 (!proofs - 1)
       else if top && word = "where" then (
         match !pending with
         | Some (first, keyword) when List.mem keyword ["namespace"; "locale"; "context"] ->
             pending := None; emit (Open (line first)); begins := true :: !begins
         | Some (_, "bundle") -> begins := false :: !begins
         | _ -> ())
       else if name && !depth = 0 && word = "bundle" && !proofs > 0 then begins := false :: !begins
       else if name && !depth = 0 && word = "end" && !begins <> [] then (
         let closes = List.hd !begins in
         begins := List.tl !begins;
         if closes then (close_pending (); emit (Close (line token.range.start))))
       else if top && word = "end" then (close_pending (); emit (Close (line token.range.start)))
       else if top && List.mem word Keywords.commands then (
         close_pending ();
         match word with
         | "section" | "subsection" | "subsubsection" ->
             emit (Heading ((if word = "section" then 1 else if word = "subsection" then 2 else 3), line token.range.start))
         | _ -> pending := Some (token.range.start, word)));
      (* Documentation does not end the code before it. *)
      (match[@warning "-4"] token.kind with Documentation _ -> () | _ -> last_stop := token.range.stop);
      (match Keywords.bracket [] word with
       | Opens _ -> incr depth
       | Closes -> depth := max 0 (!depth - 1)
       | Plain -> ());
      continued := List.mem word Keywords.continuing) tokens;
  close_pending ();
  List.rev !events

(* The commands the parser delivered, including those before a malformed
   command it stopped at. *)
let parsed_document source =
  let recovered = ref None in
  match Theory_syntax.parse ~on_failure:(fun document -> recovered := Some document) source with
  | Ok document -> Some document | Error _ -> !recovered

let parsed_commands source =
  match parsed_document source with Some document -> document.Theory_syntax.commands | None -> []

let folding text =
  let source = Document_text.source text in
  let line offset = (Source.position source offset).Source.line in
  let lines (range : Source.range) = line range.start, line range.stop in
  let proofs = ref [] in
  let add_range range = proofs := Content (fst (lines range), snd (lines range)) :: !proofs in
  let rec proof (p : Proof_text.t) =
    add_range p.range;
    let commands = match p.node with Block commands | Incomplete (commands, _) -> commands | Using (_, p) -> proof p; [] | Method _ -> [] in
    List.iter step commands
  (* Only these steps contain a nested proof. *)
  and step (s : Proof_text.step) = match[@warning "-4"] s.node with
    | Have (_, _, p) | Show (_, p) | Obtain (_, _, _, p) | Consider (_, p) -> proof p
    | Scope commands -> add_range s.range; List.iter step commands
    | Bundle _ -> add_range s.range
    | Chained command -> step {s with node = command}
    | _ -> () in
  let commands = parsed_commands source in
  let parsed_events = List.concat_map (fun (command : Theory_syntax.command) ->
      let first, last = lines command.range in
      (* Only a heading folds as a section. *)
      match[@warning "-4"] command.node with
      | Heading (level, _) -> [Heading ((match level with Section -> 1 | Subsection -> 2 | Subsubsection -> 3), first)]
      | Locale {opening = true; _} | Context _ | Scope (Command.Namespace _ | Command.Include_scope _) -> [Open first]
      | Scope Command.End -> [Close first]
      | _ -> List.iter proof (Theory_syntax.proofs command); [Content (first, last)]) commands in
  (* The parser stops at a malformed command; recover structure after the
     last command it delivered. *)
  let parsed_stop = List.fold_left (fun stop (command : Theory_syntax.command) -> max stop command.range.stop) 0 commands in
  let tail = Document_text.tokens text |> Array.to_list |> List.filter (fun token -> token.Lexer.range.start >= parsed_stop) |> Array.of_list in
  let ranges = fold (parsed_events @ recover line tail) @ List.filter_map (function
      | Content (first, last) when last > first -> Some (first, last)
      | Content _ | Heading _ | Open _ | Close _ -> None) !proofs in
  (* VSCode permits one fold per starting line. Keep the widest declaration
     when its proof starts on the same line. All ranges remain properly nested. *)
  let ranges = List.sort (fun (a, x) (b, y) -> let c = compare a b in if c = 0 then compare y x else c) ranges in
  let _, ranges = List.fold_left (fun (previous, result) (first, last) ->
      if Some first = previous then previous, result else Some first,
        Object ["startLine", integer first; "endLine", integer last; "kind", String "region"] :: result) (None, []) ranges in
  Array (List.rev ranges)

(* Words the language takes only in one position, as the parser reads them
   there: [as] and [public] in an import, [relation] after
   [termination], and [arbitrary:], [rule:] and [taking] in an [induct] call.
   Elsewhere each is an ordinary name. So is a pragma's text, which the parser
   reads only before the theory's header and its commands. The result is the
   start offsets of those tokens, with the type each is shown with. *)
let positional_keywords text =
  let tokens = Document_text.tokens text in
  let count = Array.length tokens in
  let index_at = Hashtbl.create 64 in
  Array.iteri (fun index (token : Lexer.token) -> Hashtbl.replace index_at token.range.start index) tokens;
  let spelled index word = index < count && Lexer.spelling tokens.(index) = word in
  let keywords = Hashtbl.create 16 in
  let take index = Hashtbl.replace keywords tokens.(index).Lexer.range.start Keyword in
  (* Tokens are in source order, so a pragma's tokens are found from the
     first token at or after its start, without scanning the whole file for
     each of the many pragmas a generated theory may carry. *)
  let first_at offset =
    let rec search low high =
      if low >= high then low
      else
        let middle = (low + high) / 2 in
        if tokens.(middle).Lexer.range.start < offset then search (middle + 1) high else search low middle in
    search 0 count in
  let pragma (pragma : Pragma.t) =
    let rec mark index =
      if index < count && tokens.(index).Lexer.range.start < pragma.range.stop then (
        if tokens.(index).range.stop <= pragma.range.stop then
          Hashtbl.replace keywords tokens.(index).range.start Decorator;
        mark (index + 1)) in
    mark (first_at pragma.range.start) in
  let at offset f = Option.iter f (Hashtbl.find_opt index_at offset) in
  (* [open]? [import] path ([as] alias)? [public]?, where a path is names
     joined by dots. *)
  let import first =
    let index = if spelled first "open" then first + 1 else first in
    let after_name index =
      let index = ref (index + 1) in
      while spelled !index "." do index := !index + 2 done;
      !index in
    if spelled index "import" then (
      let index = after_name (index + 1) in
      let index = if spelled index "as" then (take index; after_name (index + 1)) else index in
      if spelled index "public" then take index) in
  (* [induct rule: fact taking (P) …] and [induct n arbitrary: m …]. *)
  let named : Proof_script.argument -> _ option = function
    | Name (word, range) -> Some (word, range)
    | Fact _ | Term _ | Bare_term _ | Modifier _ -> None in
  let marker (argument : Proof_script.argument) = match argument with
    | Name (word, range) when List.mem (Ident.to_string word) ["arbitrary"; "rule"] ->
        at range.start (fun index -> if spelled (index + 1) ":" then take index)
    | Name _ | Fact _ | Term _ | Bare_term _ | Modifier _ -> () in
  let rec script (s : Proof_script.t) = match s.node with
    | Call (name, arguments) when Ident.to_string name = "induct" ->
        List.iter marker arguments;
        (match List.map named arguments with
         | Some (rule, _) :: _ :: Some (taking, range) :: _
           when Ident.to_string rule = "rule" && Ident.to_string taking = "taking" -> at range.start take
         | _ -> ())
    | Call _ -> ()
    | Then (left, right) | Or_else (left, right) -> script left; script right
    | Try body | Repeat body -> script body in
  let rec proof (p : Proof_text.t) = match p.node with
    | Method s -> script s
    | Block steps | Incomplete (steps, _) -> List.iter step steps
    | Using (_, p) -> proof p
  and step (s : Proof_text.step) = command s.node
  (* Only these commands contain a nested proof. *)
  and command : Proof_text.command -> unit = function[@warning "-4"]
    | Have (_, _, p) | Show (_, p) | Obtain (_, _, _, p) | Consider (_, p) -> proof p
    | Apply s -> script s
    | Scope steps -> List.iter step steps
    | Chained c -> command c
    | _ -> () in
  let rec theory_command (c : Theory_syntax.command) =
    List.iter pragma c.pragmas;
    (* Only an import is marked. *)
    (match[@warning "-4"] c.node with
     | Import _ -> at c.range.start import
     | Recursive_function {relation; _} -> at relation.start (fun index -> if index > 0 then take (index - 1))
     | Instance instance -> List.iter theory_command instance.definitions
     | _ -> ());
    List.iter proof (Theory_syntax.proofs c) in
  Option.iter (fun (document : Theory_syntax.t) ->
      List.iter pragma document.pragmas;
      List.iter theory_command document.commands) (parsed_document (Document_text.source text));
  keywords

let classified ?(classify = fun _ -> None) text =
  let positional = positional_keywords text in
  (* A fact names its member after a dot, as [twice.def] does, and a component
     spelled like a keyword is still the fact's, not the language's. *)
  let after_dot = ref false in
  let all = Document_text.tokens text in
  (* A rule section's bucket is a keyword only where one introduces a section,
     which is to say only before the colon or the [!] that ends it. Elsewhere
     [add] and [dest] are ordinary names, and highlighting them would be
     claiming a word the language has not taken. *)
  let opens_section index name =
    List.mem name Proof_method.sections
    && not (index + 2 < Array.length all && Lexer.spelling all.(index + 1) = ":"
        && List.mem (Lexer.spelling all.(index + 2)) ["fixes"; "assumes"; "shows"; "obtains"])
    && index + 1 < Array.length all
    && (match Lexer.spelling all.(index + 1) with
        | ":" | "!" -> true
        | next -> List.mem next Proof_method.sections
                  && index + 2 < Array.length all
                  && (match Lexer.spelling all.(index + 2) with ":" | "!" -> true | _ -> false)) in
  Array.mapi (fun index token ->
      let kind : token_type option =
        match Hashtbl.find_opt positional token.Lexer.range.start with Some _ as kind -> kind | None ->
        (* Only a reserved name is a keyword. *)
        match classify token with Some _ as kind -> kind | None -> match[@warning "-4"] token.Lexer.kind with
        | Name name when List.mem name Keywords.reserved && not !after_dot -> Some Keyword
        | Type_variable _ -> Some Type
        | String _ | Character _ -> Some String
        | Documentation _ -> Some Comment
        | Name name when index > 0 && List.mem_assoc name Fact_expression.documentation
            && List.mem (Lexer.spelling all.(index - 1)) ["["; ","] -> Some Keyword
        | Name name when not !after_dot && opens_section index name -> Some Keyword
        | Name name when List.mem_assoc name Proof_method.documentation -> Some Function
        | _ -> None in
      after_dot := Lexer.spelling token = ".";
      token, kind) all

let semantic_tokens ?classify text =
  let source = Document_text.source text in
  let previous_line = ref 0 and previous_character = ref 0 in
  let values = ref [] in
  Array.iter (fun ((token : Lexer.token), kind) -> Option.iter (fun kind ->
      let first = Source.position source token.range.start and last = Source.position source token.range.stop in
      if first.line = last.line && last.character > first.character then (
        let delta_line = first.line - !previous_line in
        let delta_character = if delta_line = 0 then first.character - !previous_character else first.character in
        values := List.rev_append [integer delta_line; integer delta_character; integer (last.character - first.character); integer (token_type_index kind); integer 0] !values;
        previous_line := first.line; previous_character := first.character)) kind) (classified ?classify text);
  Object ["data", Array (List.rev !values)]
