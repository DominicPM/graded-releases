type expression =
  | Feature of string
  | Constant of bool
  | Not of expression
  | And of expression * expression
  | Or of expression * expression
  | Implies of expression * expression
  | Equivalent of expression * expression

type constraint_ = Features of expression | Implementation of { source : Yojson.Safe.t; consequence : expression option }

type parameter = { name : string; constraints : constraint_ list }

type file = { release : string; parameters : parameter list; global : constraint_ list }

let member key json =
  match json with
  | `Assoc fields -> (match List.assoc_opt key fields with Some value -> value | None -> `Null)
  | _ -> `Null

let schema_error what json =
  failwith (Printf.sprintf "Features.json: %s in %s" what (Yojson.Safe.to_string json))

let string_member key json =
  match member key json with `String text -> text | _ -> schema_error ("no string " ^ key) json

(* Connectives that fold constants and double negations, so that a
   consequence keeps the shape of the constraint it comes from. *)
let negation = function Constant value -> Constant (not value) | Not e -> e | e -> Not e

let conjunction left right = match left, right with
  | Constant true, e | e, Constant true -> e
  | Constant false, _ | _, Constant false -> Constant false
  | _ -> And (left, right)

let disjunction left right = match left, right with
  | Constant false, e | e, Constant false -> e
  | Constant true, _ | _, Constant true -> Constant true
  | _ -> Or (left, right)

let implication left right = match left, right with
  | Constant true, e -> e
  | Constant false, _ | _, Constant true -> Constant true
  | e, Constant false -> negation e
  | _ -> Implies (left, right)

let equivalence left right = match left, right with
  | Constant true, e | e, Constant true -> e
  | Constant false, e | e, Constant false -> negation e
  | _ -> Equivalent (left, right)

(* An expression with a feature fixed, folded by the connectives above, so
   that an expression without features becomes a constant. *)
let rec assign name value = function
  | Feature other when String.equal other name -> Constant value
  | (Feature _ | Constant _) as e -> e
  | Not e -> negation (assign name value e)
  | And (l, r) -> conjunction (assign name value l) (assign name value r)
  | Or (l, r) -> disjunction (assign name value l) (assign name value r)
  | Implies (l, r) -> implication (assign name value l) (assign name value r)
  | Equivalent (l, r) -> equivalence (assign name value l) (assign name value r)

let rec some_feature = function
  | Feature name -> Some name
  | Constant _ -> None
  | Not e -> some_feature e
  | And (l, r) | Or (l, r) | Implies (l, r) | Equivalent (l, r) ->
      (match some_feature l with Some _ as found -> found | None -> some_feature r)

(* Whether an expression holds whatever the features it mentions are. Each
   feature in turn is fixed both ways, and a branch ends as soon as folding
   decides it, rather than after trying every assignment of every feature. *)
let rec valid e =
  match some_feature e with
  | None -> assign "" false e = Constant true (* no feature to fix: this only folds *)
  | Some name -> valid (assign name true e) && valid (assign name false e)

(* Validate the whole tree, retaining feature expressions when possible and
   distinguishing actual implementation fields from malformed features. A
   Boolean node also has two expressions over features alone: [holds], which
   follows from the node, and [fails], which follows from its negation. A
   comparison of fields constrains no feature, so both of its are [true];
   for a node over features alone they are the node and its negation. *)
type classified = { feature : expression option; field : bool; boolean : bool; holds : expression; fails : expression }

let unconstrained = Constant true

let rec expression ~known json =
  let value = { feature = None; field = false; boolean = false; holds = unconstrained; fails = unconstrained } in
  let known_feature e = { value with feature = Some e; boolean = true; holds = e; fails = negation e } in
  let combine build ~holds ~fails left right =
    let left = expression ~known left and right = expression ~known right in
    if not (left.boolean && right.boolean) then schema_error "non-Boolean connective operand" json;
    match left.feature, right.feature with
    | Some l, Some r -> known_feature (build l r)
    | _ -> { value with field = left.field || right.field; boolean = true;
             holds = holds left right; fails = fails left right } in
  match string_member "_type" json with
  | "AST.Identifier" ->
      let name = string_member "value" json in
      if known name then known_feature (Feature name)
      else schema_error ("unknown feature or version " ^ name) json
  | "AST.Bool" ->
      (match member "value" json with
       | `Bool value -> known_feature (Constant value)
       | _ -> schema_error "no Boolean value" json)
  | "AST.UnaryOp" ->
      let op = string_member "op" json in
      if op <> "!" then schema_error ("unsupported unary operator " ^ op) json;
      let operand = expression ~known (member "expr" json) in
      if not operand.boolean then schema_error "non-Boolean negation operand" json;
      (match operand.feature with
       | Some e -> known_feature (Not e)
       | None -> { operand with holds = operand.fails; fails = operand.holds })
  | "AST.BinaryOp" ->
      let op = string_member "op" json in
      let left = member "left" json and right = member "right" json in
      (* A consequence of a connective over the consequences of its operands:
         [l ==> r] holds of features where [l] cannot hold or [r] does, so
         [not (fails l) ==> holds r] follows from it. *)
      (match op with
       | "&&" -> combine (fun l r -> And (l, r)) left right
                   ~holds:(fun l r -> conjunction l.holds r.holds) ~fails:(fun l r -> disjunction l.fails r.fails)
       | "||" -> combine (fun l r -> Or (l, r)) left right
                   ~holds:(fun l r -> disjunction l.holds r.holds) ~fails:(fun l r -> conjunction l.fails r.fails)
       | "==>" -> combine (fun l r -> Implies (l, r)) left right
                    ~holds:(fun l r -> implication (negation l.fails) r.holds) ~fails:(fun l r -> conjunction l.holds r.fails)
       | "<=>" -> combine (fun l r -> Equivalent (l, r)) left right
                    ~holds:(fun l r -> disjunction (conjunction l.holds r.holds) (conjunction l.fails r.fails))
                    ~fails:(fun l r -> disjunction (conjunction l.holds r.fails) (conjunction l.fails r.holds))
       | ">=" | "<=" | ">" | "<" | "==" | "!=" | "IN" ->
           let left = expression ~known left and right = expression ~known right in
           if left.boolean || right.boolean then schema_error "Boolean comparison operand" json;
           if not (left.field || right.field) then
             schema_error ("comparison " ^ op ^ " without an implementation field") json;
           { value with field = true; boolean = true }
       | _ -> schema_error ("unsupported binary operator " ^ op) json)
  | "Types.Field" ->
      let field = member "value" json in
      ignore (string_member "name" field);
      ignore (string_member "field" field);
      { value with field = true }
  | "AST.DotAtom" ->
      (match member "values" json with
       | `List (_ :: _ :: _ as parts) -> List.iter (fun part ->
           if string_member "_type" part <> "AST.Identifier" then schema_error "invalid field path" part;
           ignore (string_member "value" part)) parts
       | _ -> schema_error "empty or invalid field path" json);
      { value with field = true }
  | "AST.Function" ->
      let name = string_member "name" json in
      if name <> "UInt" && name <> "SInt" then schema_error ("unsupported function " ^ name) json;
      (match member "parameters" json with `List [] -> () | _ -> schema_error ("invalid parameters of " ^ name) json);
      (match member "arguments" json with
       | `List [argument] ->
           let argument = expression ~known argument in
           if argument.boolean || not argument.field then
             schema_error ("function " ^ name ^ " without an implementation field") json;
           { value with field = true }
       | _ -> schema_error ("invalid arguments of " ^ name) json)
  | "AST.Integer" ->
      (match member "value" json with `Int _ | `Intlit _ -> () | _ -> schema_error "no integer value" json);
      value
  | "Values.Value" ->
      ignore (string_member "value" json);
      value
  | "AST.Set" ->
      (match member "values" json with
       | `List values -> List.iter (fun value ->
           let element = expression ~known value in
           if element.feature <> None || element.field then schema_error "invalid set value" json) values
       | _ -> schema_error "invalid set" json);
      value
  | kind -> schema_error ("unsupported expression " ^ kind) json

let constraint_of ~known json =
  let result = expression ~known json in
  if not result.boolean then schema_error "non-Boolean constraint" json;
  match result.feature with
  | Some e -> Features e
  | None when result.field ->
      Implementation { source = json; consequence = if valid result.holds then None else Some result.holds }
  | None -> schema_error "constraint without a feature expression or implementation field" json

let constraints_of ~known json =
  match json with
  | `List items -> List.map (constraint_of ~known) items
  | `Null -> []
  | _ -> schema_error "constraints that are not a list" json

let load ~known path =
  let json = try Yojson.Safe.from_file path with Yojson.Json_error message -> failwith (path ^ ": " ^ message) in
  let release = string_member "ref" (member "version" (member "_meta" json)) in
  let parameters =
    match member "parameters" json with
    | `List items ->
        List.map (fun item -> { name = string_member "name" item; constraints = constraints_of ~known (member "constraints" item) }) items
    | _ -> schema_error "no parameter list" json
  in
  let global =
    List.filter (function Features (Constant true) -> false | _ -> true) (constraints_of ~known (member "constraints" json))
  in
  { release; parameters; global }
