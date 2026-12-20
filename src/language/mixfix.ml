(** Captures retain declaration-site terms. The elaborator substitutes them
    hygienically after inference, outside the scope of use-site binders. *)
type spellings = string list

[@@@warning "+4"]

type item =
  | Literal of spellings
  | Argument of string * int
  | Sequence of string * int * spellings
  | Binder of string
  | Binders of string
  | Numeral of string
  | Character of string
  | Text of string
  | Category of string * string

let is_literal = function
  | Literal _ -> true
  | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> false

let is_argument = function
  | Argument _ -> true
  | Literal _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> false

let is_category = function
  | Category _ -> true
  | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ -> false

let is_binder = function
  | Binder _ -> true
  | Literal _ | Argument _ | Sequence _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> false

let is_binders = function
  | Binders _ -> true
  | Literal _ | Argument _ | Sequence _ | Binder _ | Numeral _ | Character _ | Text _ | Category _ -> false

let is_sequence = function
  | Sequence _ -> true
  | Literal _ | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> false

let literal_spellings = function
  | Literal spellings -> Some spellings
  | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let value_slots = List.filter (fun item -> is_argument item || is_category item)

let slot_category = function
  | Category (_, category) -> Some category
  | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ -> None

let character_slot = function
  | Character slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Text _ | Category _ -> None

let text_slot = function
  | Text slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Category _ -> None

let binder_slot = function
  | Binder slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let argument_precedence = function
  | Argument (_, precedence) -> Some precedence
  | Literal _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let numeral_slot = function
  | Numeral slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Character _ | Text _ | Category _ -> None

let spelled_item = function
  | Literal spellings | Sequence (_, _, spellings) -> Some spellings
  | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let pattern_slot = function
  | Binder slot | Category (slot, _) -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binders _ | Numeral _ | Character _ | Text _ -> None

let binding_slot = function
  | Binder slot | Binders slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Numeral _ | Character _ | Text _ | Category _ -> None

let argument_slot = function
  | Argument (slot, _) -> Some slot
  | Literal _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let binders_slot = function
  | Binders slot -> Some slot
  | Literal _ | Argument _ | Sequence _ | Binder _ | Numeral _ | Character _ | Text _ | Category _ -> None

let item_precedence = function
  | Argument (_, precedence) | Sequence (_, precedence, _) -> Some precedence
  | Literal _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

let sequence_separator = function
  | Sequence (_, _, separator) -> Some separator
  | Literal _ | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None

(* An item that consumes a token, so that the grammar cannot loop on it. *)
let reads_token = function
  | Literal _ | Numeral _ | Character _ | Text _ -> true
  | Argument _ | Sequence _ | Binder _ | Binders _ | Category _ -> false

type capture = {value : Kernel.term; specialises : bool}

let scoped_capture value = {value; specialises = true}

let constant_scheme value =
  if not (Syntax.is_constant value) then invalid_arg "a notation constant scheme requires a constant";
  {value; specialises = false}

let equal_capture left right =
  left.specialises = right.specialises && Kernel.alpha_equal left.value right.value

type term =
  | Parameter of string
  | Constant of string
  | Captured of capture
  | Application of term * term
  | Abstraction of string * term
  | Local of string
  | Fold of term * term * string
  | Binary of term * term * term * string
  | Scalar of term * term * term * string
  | Characters of term * term * term * string
  | Call of string * term list

let constant_name = function
  | Constant name -> Some name
  | Parameter _ | Captured _ | Application _ | Abstraction _ | Local _ | Fold _ | Binary _ | Scalar _ | Characters _ | Call _ -> None

let parameter_name = function
  | Parameter name -> Some name
  | Constant _ | Captured _ | Application _ | Abstraction _ | Local _ | Fold _ | Binary _ | Scalar _ | Characters _ | Call _ -> None

type argument = Variable of string | Construct of string * string list

type equation = { arguments : argument list; body : term }

type typ =
  | Type_parameter of string
  | Type_constructor of string * typ list
  | Type_binary of string * string * string * string


(** Constructor structure and repeated parameters both constrain a template.
    Charge traversal so speculative display respects its caller's budget. *)
let type_specificity template =
  let parameters = Hashtbl.create 8 in
  let rec count template =
    Work_budget.step ();
    match template with
    | Type_parameter name ->
        if Hashtbl.mem parameters name then 1 else (Hashtbl.add parameters name (); 0)
    | Type_constructor (_, arguments) -> 1 + List.fold_left (fun n ty -> n + count ty) 0 arguments
    | Type_binary _ -> max_int / 2 in
  count template

type term_notation = { template : term; operator : term option; scope : (string * string list) list }

type expansion = Term of term_notation | Type of typ | Equations of equation list | Production of string
  | Cases of string * string list
  | Pattern of { category : string; body : string; template : term }

type mode = Both | Input | Output

type t = {
  name : Ident.t;
  pattern : item list;
  precedence : int;
  expansion : expansion;
  mode : mode;
  breaks : int list;
  glued : int list;
  preferred : bool;
  origin : Source.range option;
}

let application_precedence = 1000

let atom_precedence = application_precedence + 1

let relation_precedence = 6

let ascii spellings = List.exists (String.for_all (fun c -> Char.code c < 128)) spellings

let spelling ~unicode spellings =
  match spellings with
  | [] -> invalid_arg "Mixfix.spelling: no spellings"
  | first :: _ when unicode -> first
  | first :: _ -> Option.value ~default:first (List.find_opt (String.for_all (fun c -> Char.code c < 128)) spellings)

let rec closed = function
  | Constant _ | Captured _ -> true
  | Application (f, x) -> closed f && closed x
  | Parameter _ | Abstraction _ | Local _ | Fold _ | Binary _ | Scalar _ | Characters _ | Call _ -> false

(* The closed term a template applies to the one abstraction labelled
   [slot], with what that abstraction binds over, when it does. *)
let quantifier template slot =
  let rec labelled = function
    | Abstraction (other, body) -> (if other = slot then 1 else 0) + labelled body
    | Application (f, x) | Fold (f, x, _) -> labelled f + labelled x
    | Scalar (zero, one, positive, _) -> labelled zero + labelled one + labelled positive
    | Characters (cons, nil, element, _) -> labelled cons + labelled nil + labelled element
    | Parameter _ | Constant _ | Captured _ | Local _ | Binary _ | Call _ -> 0 in
  let rec find = function
    | Application (f, Abstraction (other, _)) when other = slot -> if closed f then Some f else None
    | Application (f, x) | Fold (f, x, _) -> (match find f with Some _ as found -> found | None -> find x)
    | Abstraction (_, body) -> find body
    | Parameter _ | Constant _ | Captured _ | Local _ | Binary _ | Scalar _ | Characters _ | Call _ -> None in
  if labelled template = 1 then find template else None

(** Decimal digits, most significant first, halved: the quotient's digits
    and the remainder. *)
let halve digits =
  let quotient, remainder = List.fold_left (fun (quotient, carry) digit ->
      let value = carry * 10 + digit in
      (value / 2) :: quotient, value mod 2) ([], 0) digits in
  let rec strip = function 0 :: (_ :: _ as rest) -> strip rest | digits -> digits in
  strip (List.rev quotient), remainder

let bits numeral =
  if numeral = "" || not (String.for_all (function '0'..'9' -> true | _ -> false) numeral) then
    invalid_arg "Mixfix.bits: not a decimal numeral";
  let rec go digits acc = match digits with
    | [] | [0] -> acc
    | _ -> let quotient, bit = halve digits in go quotient ((bit = 1) :: acc) in
  go (List.init (String.length numeral) (fun index -> Char.code numeral.[index] - Char.code '0')) []

let decimal bits =
  (* Double the decimal digits, least significant first, adding each bit. *)
  let step digits bit =
    let rec go carry = function
      | [] -> if carry = 0 then [] else [carry]
      | digit :: rest -> let value = digit * 2 + carry in (value mod 10) :: go (value / 10) rest in
    go (if bit then 1 else 0) digits in
  match List.fold_left step [] bits with
  | [] -> "0"
  | digits -> String.concat "" (List.rev_map string_of_int digits)

let type_numeral ~split ~base ~double ~successor ty =
  (* The digits from the innermost, most significant, outwards: each step
     inwards puts the digit of its constructor in front. *)
  let rec go digits ty =
    match split ty with
    | Some (name, [inner]) when String.equal name double -> go (false :: digits) inner
    | Some (name, [inner]) when String.equal name successor -> go (true :: digits) inner
    | Some (name, []) when String.equal name base && digits <> [] -> Some (true :: digits)
    | _ -> None in
  Option.map decimal (go [] ty)

let calls notation =
  let rec collect acc = function
    | Call (name, arguments) -> List.fold_left collect (name :: acc) arguments
    | Application (f, x) | Fold (f, x, _) -> collect (collect acc f) x
    | Abstraction (_, body) -> collect acc body
    | Binary (one, bit0, bit1, _) | Scalar (one, bit0, bit1, _) | Characters (one, bit0, bit1, _) ->
        collect (collect (collect acc one) bit0) bit1
    | Parameter _ | Constant _ | Captured _ | Local _ -> acc in
  match notation.expansion with
  | Equations equations -> List.sort_uniq String.compare (List.fold_left (fun acc e -> collect acc e.body) [] equations)
  | Term _ | Type _ | Production _ | Cases _ | Pattern _ -> []

exception Invalid of { item : int option; message : string }

let reject owner ?item message = raise (Invalid {item; message = "notation " ^ Ident.to_string owner ^ ": " ^ message})

(* The slots a template or scope refers to, by name. *)
let slot_index pattern slot = List.find_index (function
    | Argument (other, _) | Sequence (other, _, _) | Binder other | Binders other | Numeral other
    | Character other | Text other | Category (other, _) ->
        String.equal other slot
    | Literal _ -> false) pattern

let valid_precedence p = p >= 0 && p <= atom_precedence

(* Which items a pattern may have depends on what it expands to. *)
let check_shape owner pattern expansion =
  (match expansion with
   | Cases (combinator, constructors) ->
       if pattern <> [] then reject owner "case analysis has no pattern";
       if combinator = "" || constructors = [] then reject owner "case analysis needs a combinator and constructors";
       if List.length (List.sort_uniq String.compare constructors) <> List.length constructors then
         reject owner "case analysis names each constructor once"
   | Pattern {category; _} ->
       if List.exists (fun item -> not (is_literal item || is_binder item || is_category item)) pattern then
         reject owner "a pattern has only literals, binder slots and category slots";
       (* Where any variable may be bound, a pattern is told from a variable
          by a literal; within its own category, a binder slot alone is a
          pattern, as the last component of a tuple pattern is. *)
       if category = "binder" then (
         if not (List.exists is_literal pattern) then
           reject owner "a pattern needs a literal token")
       else if List.for_all is_category pattern then
         reject owner "a pattern of a category needs a literal or a binder slot"
   | Production _ ->
       if List.for_all is_category pattern then
         reject owner "a production needs a literal or a term slot"
   | Equations _ ->
       (* A juxtaposition of slots, one of them reading a category, as an
          application [f x y] reads its arguments, consumes a term or a
          production for each slot, so it has no unary cycle. *)
       if not (List.exists reads_token pattern)
          && not (List.length pattern >= 2 && List.exists is_category pattern) then
         reject owner "a pattern needs a literal token, a numeral, a character or a string, or two slots, one of them a category's"
   | Term _ | Type _ ->
       if not (List.exists reads_token pattern) then
         reject owner "a pattern needs a literal token, a numeral, a character or a string");
  (match expansion with
   | Production _ | Equations _ ->
       if List.exists (fun item -> not (is_literal item || is_argument item || is_category item)) pattern then
         reject owner "a production or translated notation has only literals, argument slots and category slots"
   | Cases _ | Pattern _ -> ()
   | Term _ | Type _ ->
       if List.exists is_category pattern then
         reject owner "a category slot needs a translation")

let check_spellings owner item = function
  | [] -> reject owner ~item "a literal needs a spelling"
  | spellings ->
      if List.length (List.sort_uniq String.compare spellings) <> List.length spellings then
        reject owner ~item "a literal repeats a spelling"

let check_literal owner item text =
  if text = "" || String.exists (function ' ' | '\t' | '\r' | '\n' -> true | _ -> false) text then
    reject owner ~item "a literal cannot be empty or contain whitespace";
  if not (String.is_valid_utf_8 text) then reject owner ~item "a literal must be UTF-8 text";
  (* A backtick spells only an operator in backticks, which every reader of
     source reads whatever notation is in scope. *)
  if String.contains text '`' && Option.is_none (Lexer.backticked text) then
    reject owner ~item "a literal with a backtick is one name between backticks, as `coprime`";
  (* A word that begins a command or a proof step is recognised as one
     only where a command or step may begin, so a term may spell it; a
     separator divides a command wherever it stands. *)
  if Keywords.is_separator text && not (Keywords.is_term_keyword text) then
    reject owner ~item ("reserved keyword " ^ text);
  let source = Source.make ~uri:"<notation literal>" ~version:0 text in
  let tokens = try Lexer.scan ~symbols:(Lexer.symbols [text]) (Source.whole source)
    with Lexer.Error _ -> reject owner ~item "invalid literal token" in
  (* Any other form, whatever its kinds of token, is not one literal. *)
  ((match Array.to_list tokens with
    | [{Lexer.kind = (Name _ | Numeral _ | Symbol _); range} as token]
        when range.start = 0 && range.stop = String.length text && Lexer.spelled token text -> ()
    | _ -> reject owner ~item "a literal must be exactly one name, numeral or symbol token")
   [@warning "-4"])

(* The slots of a pattern, each checked and named once. *)
let check_items owner pattern =
  let slots = ref [] in
  List.iteri (fun index -> function
      | Literal texts -> check_spellings owner index texts; List.iter (check_literal owner index) texts
      | (Argument (slot, _) | Sequence (slot, _, _) | Binder slot | Binders slot | Numeral slot | Character slot | Text slot
        | Category (slot, _)) as item ->
          let p = Option.value (item_precedence item) ~default:0 in
          Option.iter (fun separator -> check_spellings owner index separator; List.iter (check_literal owner index) separator)
            (sequence_separator item);
          if not (valid_precedence p) then reject owner ~item:index "argument precedence must be 0..1001";
          if not (Ident.valid slot) then reject owner ~item:index "invalid slot name";
          if List.mem_assoc slot !slots then reject owner ~item:index ("duplicate slot " ^ slot);
          slots := (slot, item) :: !slots) pattern;
  !slots

(* A term keyword ends the term before it, as [in] ends the bound value
   of [let x = t in u] and [then] the condition of a conditional, so a
   notation that continues a term, as an infix or postfix operator does,
   cannot spell its operator as one. Within a construct, after its
   opening literal, a term keyword is a delimiter, as [in] is in
   [Σ i in s. f i]. Only such a pattern is restricted, so every other shape
   passes. *)
let[@warning "-4"] check_continuation owner pattern =
  (match pattern with
   | (Argument _ | Sequence _) :: Literal texts :: _ ->
       List.iter (fun text -> if List.mem text Keywords.term_keywords then
           reject owner ~item:1 ("term keyword " ^ text ^ " cannot continue a term")) texts
   | _ -> ())

(* The outer syntax finds a term's extent by its parentheses and braces
   (Keywords.bracket), so a pattern pairs them, each spelled one way.
   Square brackets need not pair, as in the interval ]a, b[. Only literals
   and separators can delimit, so every other item passes. *)
let[@warning "-4"] check_brackets owner pattern =
  let delimiting text = Keywords.bracket [] text <> Keywords.Plain in
  let closers = List.fold_left (fun (index, open_) item ->
      (match item with
       | Literal texts when List.exists delimiting texts ->
           if List.length texts > 1 then reject owner ~item:index "a parenthesis or brace has no other spelling";
           let text = List.hd texts in
           (match Keywords.bracket [] text, open_ with
            | Opens closing, _ -> index + 1, closing :: open_
            | Closes, expected :: rest when expected = text -> index + 1, rest
            | (Closes | Plain), ([] | _ :: _) ->
                reject owner ~item:index ("unmatched " ^ text ^ "; a pattern pairs its parentheses and braces"))
       | Sequence (_, _, separator) when List.exists delimiting separator ->
           reject owner ~item:index "a separator cannot be a parenthesis or brace"
       | _ -> index + 1, open_)) (0, []) pattern in
  (match closers with
   | _, closing :: _ -> reject owner ("expected " ^ closing ^ "; a pattern pairs its parentheses and braces")
   | _, [] -> ())

(* The templates of the expansion, which use each slot as its kind allows and
   every slot somewhere. Returns where each argument slot was placed, for the
   declared scopes. *)
let check_templates owner pattern expansion slots =
  let slots = ref slots in
  let item_of = slot_index pattern in

  let used = Hashtbl.create 8 in
  let nodes = ref 0 in
  (* A term's binder slot may label several abstractions, side by side, each
     binding the variable written there: [A n =O[n → F] B n] abstracts both
     [A n] and [B n] over [n]. A pattern's template binds each slot once. *)
  let shared = match expansion with Term _ -> true | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> false in
  let pattern_template = match expansion with Pattern _ -> true | Term _ | Type _ | Equations _ | Production _ | Cases _ -> false in
  let once slot =
    if Hashtbl.mem used slot && not shared then
      reject owner ?item:(item_of slot) ("binder " ^ slot ^ " is used more than once in a pattern's template");
    Hashtbl.replace used slot 1 in
  (* Each slot may be used only as its kind allows. *)
  let[@warning "-4"] use slot kind =
    match List.assoc_opt slot !slots with
    | Some (Argument _) when kind = `Argument -> Hashtbl.replace used slot 1
    | Some (Sequence _) when kind = `Sequence -> Hashtbl.replace used slot 1
    | Some (Numeral _) when kind = `Numeral -> Hashtbl.replace used slot 1
    | Some (Character _) when kind = `Character -> Hashtbl.replace used slot 1
    | Some (Text _) when kind = `Text -> Hashtbl.replace used slot 1
    | Some (Binder _ | Binders _) when kind = `Binder -> once slot
    (* A pattern's category slot binds what its pattern binds. *)
    | Some (Category _) when kind = `Binder && pattern_template -> once slot
    | Some _ -> reject owner ?item:(item_of slot) ("wrong kind of slot " ^ slot)
    | None -> reject owner ("unknown slot " ^ slot) in
  (* [locals] are the template's own bound variables in scope, and
     [enclosing] the binder slots whose abstractions enclose the node. *)
  let placements = ref [] in
  (* The string slots whose element template encloses the node, in which
     the slot stands for one character of its string, and the character
     slots whose scalar's positive template encloses it, in which a binary
     numeral spells the character's code. *)
  let elements = ref [] and scalars = ref [] in
  let within cell slot action =
    let outer = !cell in
    cell := slot :: outer;
    Fun.protect ~finally:(fun () -> cell := outer) action in
  let rec visit locals enclosing depth = function
    | _ when depth > 128 || !nodes >= 1024 -> reject owner "expansion exceeds its structural limit"
    | tree ->
        incr nodes;
        let recur = visit locals enclosing (depth + 1) in
        match tree with
        | Parameter slot -> use slot `Argument; placements := (slot, enclosing) :: !placements
        | Constant name -> if name = "" then reject owner "empty constant name"
        | Captured _ -> ()
        | Local name -> if not (List.mem name locals) then reject owner ("unbound template variable " ^ name)
        | Application (f, x) -> recur f; recur x
        | Abstraction (slot, body) when List.mem_assoc slot !slots ->
            use slot `Binder;
            if List.mem slot enclosing then
              reject owner ?item:(item_of slot) ("binder " ^ slot ^ " labels an abstraction inside another it labels");
            visit (slot :: locals) (slot :: enclosing) (depth + 1) body
        | Abstraction (name, body) ->
            if name = "" then reject owner "empty template variable";
            visit (name :: locals) enclosing (depth + 1) body
        | Fold (cons, nil, slot) ->
            use slot `Sequence; recur cons; recur nil
        | Binary (one, bit0, bit1, slot) ->
            if not (List.mem slot !scalars) then use slot `Numeral;
            List.iter (fun template -> if not (closed template) then reject owner "binary digits must be closed templates")
              [one; bit0; bit1];
            recur one; recur bit0; recur bit1
        | Scalar (zero, one, positive, slot) ->
            if not (List.mem slot !elements) then use slot `Character;
            if not (closed zero && closed one) then reject owner "a scalar's zero and one must be closed templates";
            recur zero; recur one;
            within scalars slot (fun () -> recur positive)
        | Characters (cons, nil, element, slot) ->
            use slot `Text;
            if not (closed cons && closed nil) then reject owner "a string's constructors must be closed templates";
            recur cons; recur nil;
            within elements slot (fun () -> recur element)
        | Call _ -> reject owner "only a translation calls a notation" in
  (* An equation's variables stand for its arguments; a call passes
     variables on, and never stands at the root of a body, so translation
     and its inversion both descend. *)
  let equation (equation : equation) =
    let arguments = value_slots pattern in
    if List.length equation.arguments <> List.length arguments then reject owner "an equation takes each argument slot";
    let variables = List.concat_map (fun (argument, item) -> match argument, item with
        | Variable name, _ -> [name]
        | Construct (_, names), item ->
            if is_category item then names else reject owner "only a category slot is matched against a production")
        (List.combine equation.arguments arguments) in
    if List.length (List.sort_uniq String.compare variables) <> List.length variables then
      reject owner "an equation binds each variable once";
    let rec body root locals depth = function
      | _ when depth > 128 || !nodes >= 1024 -> reject owner "expansion exceeds its structural limit"
      | tree ->
          incr nodes;
          let recur = body false locals (depth + 1) in
          match tree with
          | Parameter name -> if not (List.mem name variables) then reject owner ("unbound equation variable " ^ name)
          | Constant name -> if name = "" then reject owner "empty constant name"
          | Captured _ -> ()
          | Local name -> if not (List.mem name locals) then reject owner ("unbound template variable " ^ name)
          | Application (f, x) -> recur f; recur x
          | Abstraction (name, inner) -> body false (name :: locals) (depth + 1) inner
          | Call (_, arguments) ->
              if root then reject owner "a call cannot be the whole of an equation's body";
              List.iter (fun argument -> match parameter_name argument with
                  | Some name when List.mem name variables -> ()
                  | Some _ | None -> reject owner "a call passes equation variables") arguments
          | Fold _ | Binary _ | Scalar _ | Characters _ ->
              reject owner "a translation has no sequence, numeral, character or string templates" in
    body true [] 0 equation.body in
  let rec visit_type depth = function
    | _ when depth > 128 || !nodes >= 1024 -> reject owner "expansion exceeds its structural limit"
    | tree ->
        incr nodes;
        match tree with
        | Type_parameter slot -> use slot `Argument
        | Type_constructor (name, arguments) ->
            if name = "" then reject owner "empty type constructor name";
            List.iter (visit_type (depth + 1)) arguments
        | Type_binary (base, double, successor, slot) ->
            if base = "" || double = "" || successor = "" then reject owner "empty type constructor name";
            use slot `Numeral in
  let iterated = List.filter is_binders pattern in
  let single = List.filter is_binder pattern in
  (* Only the shape of the two lists matters, and the kind of the last item. *)
  ((match iterated, single, List.rev pattern with
    | [], _, _ | [_], [], Argument _ :: _ -> ()
    | [Binders slot], [], _ when (match expansion with
        | Term {template; _} -> Option.is_some (quantifier template slot)
        | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> false) -> ()
    | [_], [], _ ->
        reject owner "a pattern iterating over binders must end with an argument slot, or bind them by one closed quantifier"
    | _ -> reject owner "binders must be the only binder slot")
   [@warning "-4"]);
  (match expansion with
   | Term {template; _} -> visit [] [] 0 template
   | Pattern {body; template; _} ->
       if List.mem_assoc body !slots then reject owner "the body of a pattern is not one of its slots";
       slots := (body, Argument (body, 0)) :: !slots;
       visit [] [] 0 template
   | Equations [] -> reject owner "a translation needs an equation"
   | Equations equations ->
       List.iter equation equations;
       List.iter (fun (slot, _) -> Hashtbl.replace used slot 1) !slots
   | Production _ | Cases _ -> List.iter (fun (slot, _) -> Hashtbl.replace used slot 1) !slots
   | Type body ->
       if List.exists (fun item -> is_binder item || is_binders item || is_sequence item) pattern then
         reject owner "type notation cannot contain term binders or sequence slots";
       visit_type 0 body);
  List.iter (fun (slot, _) -> if not (Hashtbl.mem used slot) then reject owner ?item:(item_of slot) ("unused slot " ^ slot)) !slots;
  !placements

let check_scopes owner pattern scope slots placements =
  let slots = ref slots and placements = ref placements in
  let item_of = slot_index pattern in
  List.iter (fun (binder, scoped) ->
      (match List.assoc_opt binder !slots with
       | Some item when is_binder item || is_binders item -> ()
       | Some _ | None -> reject owner ?item:(item_of binder) ("only a binder slot has a scope, not " ^ binder));
      List.iter (fun slot ->
          (match List.assoc_opt slot !slots with
           | Some item when is_argument item -> ()
           | Some _ | None -> reject owner ?item:(item_of slot) ("a binder scopes over argument slots, not " ^ slot));
          if List.exists (fun (placed, enclosing) -> placed = slot && not (List.mem binder enclosing)) !placements then
            reject owner ?item:(item_of slot) ("slot " ^ slot ^ " is in the scope of " ^ binder ^ " but placed outside its abstraction"))
        scoped) scope

let check_layout owner pattern ~breaks ~glued =
  if List.exists (fun index -> index <= 0 || index >= List.length pattern) breaks then
    reject owner "a line break stands between two items of the pattern";
  if List.exists (fun index -> index <= 0 || not (Option.fold ~none:false ~some:is_literal (List.nth_opt pattern index))) glued then
    reject owner "a glued literal follows another item of the pattern"

let make ?(mode = Both) ?(breaks = []) ?(glued = []) ?(preferred = false) ~name ~pattern ~precedence ~expansion () =
  if not (valid_precedence precedence) || precedence = application_precedence then
    reject name "precedence must be 0..999 or 1001 (an atom)";
  if List.length pattern > 128 then reject name "pattern exceeds 128 items";
  check_shape name pattern expansion;
  (* Were a juxtaposition an atom, it could stand as an argument of an
     application, so [g a b] would also read [g (a b)]. *)
  (match expansion with
   | Equations _ when not (List.exists reads_token pattern) && precedence > application_precedence ->
       reject name "a juxtaposition of slots reads below application, at a precedence under 1000"
   | Term _ | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> ());
  let slots = check_items name pattern in
  check_continuation name pattern;
  check_brackets name pattern;
  let placements = check_templates name pattern expansion slots in
  (match expansion with
   | Term {template = _; operator; scope} ->
       check_scopes name pattern scope slots placements;
       if not (Option.fold ~none:true ~some:closed operator) then reject name "an operator must be a closed template"
   | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> ());
  check_layout name pattern ~breaks ~glued;
  {name; pattern; precedence; expansion; mode; breaks = List.sort_uniq Int.compare breaks;
   glued = List.sort_uniq Int.compare glued; preferred; origin = None}

let term_template notation = match notation.expansion with
  | Term {template; _} -> Some template
  | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> None

let template_head notation = match term_template notation with
  | Some template ->
      let rec head = function
        | Application (f, _) -> head f
        | Constant name -> Some name
        | Captured capture ->
            Option.map fst (Syntax.as_constant (fst (Syntax.strip_applications capture.value)))
        | Parameter _ | Abstraction _ | Binary _ | Scalar _ | Characters _ | Local _ | Call _ | Fold _ -> None in
      head template
  | None -> None

let template_constants notation =
  let rec count = function
    | Constant _ | Captured _ -> 1
    | Application (f, x) | Fold (f, x, _) -> count f + count x
    | Abstraction (_, body) -> count body
    | Parameter _ | Local _ | Binary _ | Scalar _ | Characters _ | Call _ -> 0 in
  match term_template notation with Some template -> count template | None -> 0

let type_template notation = match notation.expansion with
  | Type template -> Some template
  | Term _ | Equations _ | Production _ | Cases _ | Pattern _ -> None

let translation_equations notation = match notation.expansion with
  | Equations equations -> Some equations
  | Term _ | Type _ | Production _ | Cases _ | Pattern _ -> None

let production_category notation = match notation.expansion with
  | Production category -> Some category
  | Term _ | Type _ | Equations _ | Cases _ | Pattern _ -> None

let case_constructors notation = match notation.expansion with
  | Cases (combinator, constructors) -> Some (combinator, constructors)
  | Term _ | Type _ | Equations _ | Production _ | Pattern _ -> None

let pattern_parts notation = match notation.expansion with
  | Pattern {category; body; template} -> Some (category, body, template)
  | Term _ | Type _ | Equations _ | Production _ | Cases _ -> None

let is_type_notation notation = Option.is_some (type_template notation)

let is_translation notation = Option.is_some (translation_equations notation)

let is_term_or_translation notation = Option.is_some (term_template notation) || is_translation notation

let juxtaposition notation = is_term_or_translation notation && not (List.exists reads_token notation.pattern)

let is_pattern notation = Option.is_some (pattern_parts notation)

let is_cases notation = Option.is_some (case_constructors notation)

let syntax_category notation = match production_category notation with
  | Some category -> Some category
  | None -> Option.map (fun (category, _, _) -> category) (pattern_parts notation)

let term_expansion ?operator ?(scope = []) template = Term {template; operator; scope}

let operator notation = match notation.expansion with
  | Term {operator; _} -> operator
  | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> None

let operator_literals notation =
  let rec run = function
    | item :: rest -> (match literal_spellings item with
        | Some spellings -> spellings :: run rest
        | None -> [])
    | [] -> [] in
  let rec first = function
    | item :: rest -> if Option.is_some (literal_spellings item) then run (item :: rest) else first rest
    | [] -> [] in
  first notation.pattern

let[@warning "-4"] infix_operands notation =
  match notation.expansion with
  | Term _ | Equations _ ->
      (match notation.pattern with
       | Argument (left, left_precedence) :: (_ :: _ as rest) ->
           (match List.rev rest with
            | Argument (right, right_precedence) :: (_ :: _ as literals) when List.for_all is_literal literals ->
                Some ((left, left_precedence), (right, right_precedence))
            | _ -> None)
       | _ -> None)
  | Type _ | Production _ | Cases _ | Pattern _ -> None

let[@warning "-4"] prefix_operand notation =
  match notation.expansion, List.rev notation.pattern with
  | (Term _ | Equations _), Argument (operand, precedence) :: (_ :: _ as literals) when List.for_all is_literal literals ->
      Some (operand, precedence)
  | (Term _ | Equations _ | Type _ | Production _ | Cases _ | Pattern _), _ -> None

let scope notation = match notation.expansion with
  | Term {scope; _} -> scope
  | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> []

let iteration notation =
  match List.find_map binders_slot notation.pattern, List.rev notation.pattern with
  | Some binders, last :: _ -> Option.map (fun body -> binders, body) (argument_slot last)
  | (Some _ | None), ([] | _ :: _) -> None

let quantified notation =
  match iteration notation, List.find_map binders_slot notation.pattern, notation.expansion with
  | None, Some binders, Term {template; _} -> Option.map (fun f -> binders, f) (quantifier template binders)
  | Some _, _, _ | None, None, _ | None, Some _, (Type _ | Equations _ | Production _ | Cases _ | Pattern _) -> None

let exposed notation =
  let placements = ref [] in
  let rec visit enclosing = function
    | Parameter slot -> placements := (slot, enclosing) :: !placements
    | Constant _ | Captured _ | Local _ -> ()
    | Application (f, x) | Fold (f, x, _) -> visit enclosing f; visit enclosing x
    | Binary _ | Scalar _ | Call _ -> ()
    | Characters (_, _, element, _) -> visit enclosing element
    | Abstraction (slot, body) -> visit (slot :: enclosing) body in
  (match notation.expansion with Term {template; _} -> visit [] template | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> ());
  let iterated = iteration notation in
  List.concat_map (fun (binder, scoped) ->
      List.filter_map (fun (slot, enclosing) ->
          let under = List.mem binder enclosing
            || (match iterated with Some (binders, final) -> binders = binder && slot <> final | None -> false) in
          if under && not (List.mem slot scoped) then Some (binder, slot) else None) !placements)
    (scope notation)
  |> List.sort_uniq compare

let rec equal_term a b = match a, b with
  | Captured x, Captured y -> equal_capture x y
  | Parameter x, Parameter y | Constant x, Constant y | Local x, Local y -> String.equal x y
  | Application (f, x), Application (g, y) -> equal_term f g && equal_term x y
  | Abstraction (slot, body), Abstraction (slot', body') -> String.equal slot slot' && equal_term body body'
  | Fold (cons, nil, slot), Fold (cons', nil', slot') -> equal_term cons cons' && equal_term nil nil' && String.equal slot slot'
  | Binary (one, bit0, bit1, slot), Binary (one', bit0', bit1', slot')
  | Scalar (one, bit0, bit1, slot), Scalar (one', bit0', bit1', slot')
  | Characters (one, bit0, bit1, slot), Characters (one', bit0', bit1', slot') ->
      equal_term one one' && equal_term bit0 bit0' && equal_term bit1 bit1' && String.equal slot slot'
  | Call (callee, arguments), Call (callee', arguments') -> String.equal callee callee' && List.equal equal_term arguments arguments'
  | (Captured _ | Parameter _ | Constant _ | Local _ | Application _ | Abstraction _ | Fold _ | Binary _
    | Scalar _ | Characters _ | Call _), _ -> false

(* The polymorphic comparisons below are on names, numbers and source
   positions only; every kernel term is compared by [equal_term]. *)
let equal_expansion a b = match a, b with
  | Term {template; operator; scope}, Term {template = template'; operator = operator'; scope = scope'} ->
      equal_term template template' && Option.equal equal_term operator operator' && scope = scope'
  | Type body, Type body' -> body = body'
  | Equations equations, Equations equations' ->
      List.equal (fun (e : equation) (e' : equation) -> e.arguments = e'.arguments && equal_term e.body e'.body) equations equations'
  | Production category, Production category' -> String.equal category category'
  | Cases (combinator, constructors), Cases (combinator', constructors') ->
      String.equal combinator combinator' && List.equal String.equal constructors constructors'
  | Pattern {category; body; template}, Pattern {category = category'; body = body'; template = template'} ->
      String.equal category category' && String.equal body body' && equal_term template template'
  | (Term _ | Type _ | Equations _ | Production _ | Cases _ | Pattern _), _ -> false

let equal a b =
  a == b ||
  (Ident.components a.name = Ident.components b.name && a.pattern = b.pattern && a.precedence = b.precedence
   && equal_expansion a.expansion b.expansion
   && a.mode = b.mode && a.breaks = b.breaks && a.glued = b.glued && a.preferred = b.preferred
   && Option.equal Source.same_extent a.origin b.origin)

let locate origin notation = {notation with origin = Some origin}

let readable notation = if notation.mode = Output then {notation with mode = Both} else notation

let constants notation =
  let rec collect acc = function
    | Parameter _ | Captured _ | Local _ | Call _ -> acc
    | Constant name -> name :: acc
    | Application (f, x) | Fold (f, x, _) -> collect (collect acc f) x
    | Binary (one, bit0, bit1, _) | Scalar (one, bit0, bit1, _) | Characters (one, bit0, bit1, _) ->
        collect (collect (collect acc one) bit0) bit1
    | Abstraction (_, body) -> collect acc body in
  match notation.expansion with
  | Term {template; operator; _} -> List.sort_uniq String.compare (collect (Option.fold ~none:[] ~some:(collect []) operator) template)
  | Equations equations ->
      List.sort_uniq String.compare (List.fold_left (fun acc equation -> collect acc equation.body) [] equations)
  | Cases (combinator, constructors) -> List.sort_uniq String.compare (combinator :: constructors)
  | Pattern {template; _} -> List.sort_uniq String.compare (collect [] template)
  | Type _ | Production _ -> []

let captures notation =
  let rec collect acc = function
    | Parameter _ | Constant _ | Local _ | Call _ -> acc
    | Captured capture -> capture.value :: acc
    | Application (f, x) | Fold (f, x, _) -> collect (collect acc f) x
    | Binary (one, bit0, bit1, _) | Scalar (one, bit0, bit1, _) | Characters (one, bit0, bit1, _) ->
        collect (collect (collect acc one) bit0) bit1
    | Abstraction (_, body) -> collect acc body in
  match notation.expansion with
  | Term {template; operator; _} -> List.rev (collect (Option.fold ~none:[] ~some:(collect []) operator) template)
  | Equations equations -> List.rev (List.fold_left (fun acc equation -> collect acc equation.body) [] equations)
  | Pattern {template; _} -> List.rev (collect [] template)
  | Type _ | Production _ | Cases _ -> []

let map_captures f notation =
  let rec map = function
    | (Parameter _ | Constant _ | Local _) as term -> term
    | Call (name, arguments) -> Call (name, List.map map arguments)
    | Captured capture when capture.specialises -> Captured (scoped_capture (f capture.value))
    | Captured _ as term -> term
    | Application (head, argument) -> Application (map head, map argument)
    | Abstraction (slot, body) -> Abstraction (slot, map body)
    | Fold (cons, nil, slot) -> Fold (map cons, map nil, slot)
    | Binary (one, bit0, bit1, slot) -> Binary (map one, map bit0, map bit1, slot)
    | Scalar (zero, one, positive, slot) -> Scalar (map zero, map one, map positive, slot)
    | Characters (cons, nil, element, slot) -> Characters (map cons, map nil, map element, slot) in
  match notation.expansion with
  | Term ({template; operator; _} as term) ->
      {notation with expansion = Term {term with template = map template; operator = Option.map map operator}}
  | Equations equations ->
      {notation with expansion = Equations (List.map (fun equation -> {equation with body = map equation.body}) equations)}
  | Pattern pattern -> {notation with expansion = Pattern {pattern with template = map pattern.template}}
  | Type _ | Production _ | Cases _ -> notation

let type_constructors notation =
  let rec collect acc = function
    | Type_parameter _ -> acc
    | Type_constructor (name, arguments) ->
        List.fold_left collect ((name, List.length arguments) :: acc) arguments
    | Type_binary (base, double, successor, _) -> (base, 0) :: (double, 1) :: (successor, 1) :: acc in
  match notation.expansion with
  | Type body -> List.sort_uniq compare (collect [] body)
  | Term _ | Equations _ | Production _ | Cases _ | Pattern _ -> []
