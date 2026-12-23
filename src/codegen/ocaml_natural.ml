[@@@warning "+4"]

open Pretty

let module_name = "Hybrid_natural"

(* The support module's own helpers: whether one natural is unboxed, the
   [int] an unboxed natural is, whether two naturals are both unboxed, and
   the natural an [int] is. The model's roles answer each of these, so the
   generated code never reinterprets a value of the model's type. *)
type helper = Small | Value | Both | Natural

(* An item of the support module's structure: the comment before it, if
   any, and its definition. *)
type item = {comment : string option; definition : Pretty.t}

(* Each role with a native fast path: its name in the support module, the
   types of its signature over the natural type [t], its result last, the
   helpers its definition uses, and the items that define it, given the
   role's own operation. *)
type operation = {name : string; signature : string -> string list; helpers : helper list; items : string -> item list}

(* The layouts below are those ocamlformat's default profile gives these
   forms, so that the module is its fixed point whatever the length of the
   natural type's and operations' spellings. *)

(* An application, its arguments each on a line of its own when it does
   not fit. *)
let call operation arguments =
  group (text operation ^^ nest 2 (concat (List.map (fun argument -> space ^^ text argument) arguments)))

(* A conditional on one line; otherwise with [else] on a line of its own,
   and the branch after [then] on a line of its own too when it does not fit
   after it. A branch that does not fit after [else] starts a line. *)
let conditional condition consequent alternative =
  group (group (text ("if " ^ condition ^ " then") ^^ nest 2 (space ^^ consequent)) ^^ space ^^
         group (text "else" ^^ nest 2 (space ^^ alternative)))

(* A local binding, whose bound expression starts a line of its own, with
   [in] after it on another, when the binding does not fit on one line. *)
let binding pattern value body =
  group (text ("let " ^ pattern ^ " =") ^^ nest 2 (space ^^ value) ^^ space ^^ text "in") ^^ hardline ^^ body

(* An inlined definition: each parameter, and the [=] with the result's
   type, stays on the header's line when it fits there, and otherwise starts
   a line of its own four columns in; the body follows on the header's line
   when the whole fits, and otherwise starts a line two columns in. *)
let definition ?result name parameters body =
  let equals = match result with Some result -> ": " ^ result ^ " =" | None -> "=" in
  group (text ("let[@inline] " ^ name) ^^
         nest 4 (concat (List.map (fun parameter -> group (space ^^ text parameter)) parameters) ^^ group (space ^^ text equals)) ^^
         nest 2 (space ^^ body))

let item ?comment definition = {comment; definition}

let unary t = [t; t]
let binary result t = [t; t; result t]

let operation : Natural_model.role -> operation option = function
  | Literal | Decimal | Is_small | To_small -> None
  | Small_literal -> Some {name = "of_small"; signature = (fun t -> ["int"; t]); helpers = [Natural];
      items = fun own -> [item (definition "of_small" ["value"]
          (conditional "value >= 0" (text "natural value") (call own ["value"])))]}
  | Successor -> Some {name = "successor"; signature = unary; helpers = [Small; Value; Natural];
      items = fun own -> [item ~comment:"(* Only the successor of [max_int] is negative as an [int]. *)"
          (definition "successor" ["n"] (conditional "small n"
             (binding "next" (text "value n + 1") (conditional "next > 0" (text "natural next") (call own ["n"])))
             (call own ["n"])))]}
  | Predecessor -> Some {name = "predecessor"; signature = unary; helpers = [Small; Value; Natural];
      items = fun own -> [item (definition "predecessor" ["n"] (conditional "small n"
          (conditional "value n = 0" (text "n") (text "natural (value n - 1)")) (call own ["n"])))]}
  | Add -> Some {name = "add"; signature = binary Fun.id; helpers = [Both; Value; Natural];
      items = fun own -> [item ~comment:"(* Two nonnegative ints overflow exactly when their sum is negative. *)"
          (definition "add" ["m"; "n"] (conditional "both m n"
             (binding "sum" (text "value m + value n") (conditional "sum >= 0" (text "natural sum") (call own ["m"; "n"])))
             (call own ["m"; "n"])))]}
  | Subtract -> Some {name = "subtract"; signature = binary Fun.id; helpers = [Both; Value; Natural];
      items = fun own -> [item (definition "subtract" ["m"; "n"] (conditional "both m n"
          (conditional "value m <= value n" (text "natural 0") (text "natural (value m - value n)"))
          (call own ["m"; "n"])))]}
  | Multiply -> Some {name = "multiply"; signature = binary Fun.id; helpers = [Both; Value; Natural];
      items = fun own -> [
        item ~comment:"(* Factors below this power of two have a product that fits in an [int],\n   \
                       and two nonnegative ints are below it exactly when their disjunction is. *)"
          (text "let multiply_bound = 1 lsl ((Sys.int_size - 1) / 2)");
        item (definition "multiply" ["m"; "n"] (conditional "both m n && value m lor value n < multiply_bound"
          (text "natural (value m * value n)") (call own ["m"; "n"])))]}
  | Equal -> Some {name = "equal"; signature = binary (fun _ -> "bool"); helpers = [Small];
      (* The conjunction is parenthesised on one line, and on several each
         of its operands after the first starts a line under the
         disjunction's operator. *)
      items = fun own -> [item ~comment:"(* A natural that fits in an [int] is never boxed, so two naturals are\n   \
                                         equal with one of them unboxed exactly when they are the same word. *)"
          (definition "equal" ["m"; "n"] (group (text "m == n" ^^ space ^^ text "|| " ^^
             group (if_broken empty (text "(") ^^ text "(not (small m))" ^^
                    nest 3 (space ^^ text "&& (not (small n))" ^^ space ^^ text "&& " ^^ call own ["m"; "n"]) ^^
                    if_broken empty (text ")")))))]}
  | Compare -> Some {name = "less_equal"; signature = binary (fun _ -> "bool"); helpers = [Both; Value];
      items = fun own -> [item (definition "less_equal" ["m"; "n"]
          (conditional "both m n" (text "value m <= value n") (call own ["m"; "n"])))]}
  | Divide_remainder -> Some {name = "divide_remainder"; signature = binary (fun t -> t ^ " * " ^ t);
      helpers = [Both; Value; Natural];
      items = fun own -> [item (definition "divide_remainder" ["m"; "n"] (conditional "both m n && value n <> 0"
          (text "(natural (value m / value n), natural (value m mod value n))") (call own ["m"; "n"])))]}
  | Low_bits -> Some {name = "low_bits"; signature = (fun t -> [t; "int64"]); helpers = [Small; Value];
      items = fun own -> [item (definition "low_bits" ["n"]
          (conditional "small n" (text "Int64.of_int (value n)") (call own ["n"])))]}
  | Index -> Some {name = "index"; signature = (fun t -> [t; "int option"]); helpers = [Small; Value];
      items = fun own -> [item (definition "index" ["n"] (conditional "small n" (text "Some (value n)") (call own ["n"])))]}
  | Of_index -> Some {name = "of_index"; signature = (fun t -> ["int"; t]); helpers = [Natural];
      items = fun own -> [item (definition "of_index" ["index"]
          (conditional "index >= 0" (text "natural index") (call own ["index"])))]}
  | Slot -> Some {name = "slot"; signature = (fun t -> [t; "int"]); helpers = [Small; Value];
      items = fun own -> [item (definition "slot" ["n"] (conditional "small n" (text "value n") (call own ["n"])))]}

(* The operations that one component of a role's own result gives: the
   quotient and the remainder of a division, each computed alone on small
   operands and otherwise taken from the model's pair. *)
let components : Natural_model.role -> operation list = function
  | Divide_remainder ->
      let component name native own_component = {name; signature = binary Fun.id; helpers = [Both; Value; Natural];
          items = fun own -> [item (definition name ["m"; "n"] (conditional "both m n && value n <> 0" (text native)
            (binding own_component (call own ["m"; "n"]) (text name))))]} in
      [component "quotient" "natural (value m / value n)" "quotient, _";
       component "remainder" "natural (value m mod value n)" "_, remainder"]
  | Literal | Small_literal | Successor | Add | Subtract | Multiply | Equal | Compare | Predecessor | Low_bits
  | Index | Of_index | Slot | Decimal | Is_small | To_small -> []

let routed (model : Natural_model.t) =
  List.concat_map (fun (role, path) ->
      List.map (fun operation -> operation, path) (Option.to_list (operation role) @ components role)) model.operations

let division (model : Natural_model.t) =
  match model.representation with
  | Hybrid when List.mem_assoc Natural_model.Divide_remainder model.operations ->
      Some ([module_name; "divide_remainder"], [module_name; "quotient"], [module_name; "remainder"])
  | Hybrid | External -> None

let route (model : Natural_model.t) =
  {model with operations = List.map (fun (role, path) -> match operation role with
       | Some {name; _} -> role, [module_name; name]
       | None -> role, path) model.operations}

(* As ocamlformat fills it within the margin. *)
let documentation =
  "(** Inline arithmetic on the naturals that fit in an [int], each held as that\n    \
   [int] itself, unboxed. Every operation has the meaning of the natural\n    \
   model's own, which it calls for any other natural or where the native result\n    \
   could overflow. Equality alone needs no call when just one natural is\n    \
   unboxed: the two are then different. *)"

(* The items of the module's signature or structure, each laid out within
   the margin less the two columns they are indented by, with a comment
   before an item on the lines above it. As ocamlformat does, consecutive
   items of one line each, of the same kind and the later without a
   comment, are not separated by an empty line; all others are. *)
let body items =
  let render {comment; definition} = comment, render ~width:78 definition in
  let kind text = Graded.Internal_error.head (String.split_on_char ' ' text) in
  let single text = not (String.contains text '\n') in
  let rec join = function
    | (_, first) :: ((comment, second) :: _ as rest) ->
        (if single first && single second && comment = None && kind first = kind second then "\n" else "\n\n") ^ join_from rest
    | _ -> ""
  and join_from = function
    | (comment, text) :: _ as items -> Option.fold ~none:"" ~some:(fun comment -> comment ^ "\n") comment ^ text ^ join items
    | [] -> "" in
  String.split_on_char '\n' (join_from (List.map render items))
  |> List.map (fun line -> if line = "" then "" else "  " ^ line) |> String.concat "\n"

let signature ~spell_type (model : Natural_model.t) =
  let t = spell_type model.target_type in
  "module " ^ module_name ^ " : sig\n" ^
  body (List.map (fun ({name; signature; _}, _) ->
      item (group (text ("val " ^ name ^ " :") ^^ nest 2 (space ^^ separate (text " ->" ^^ space) (List.map text (signature t))))))
      (routed model))
  ^ "\nend"

let interface ~spell_type model = documentation ^ "\n" ^ signature ~spell_type model

(* A helper's definition, after those it uses. *)
let helper t path = function
  | Small -> item (definition "small" ["(n : " ^ t ^ ")"] (call (path Natural_model.Is_small) ["n"]))
  | Value -> item (definition "value" ["(n : " ^ t ^ ")"] ~result:"int" (call (path Natural_model.To_small) ["n"]))
  (* Each tag test is made on a value of the model's own type, which the
     compiler cannot know to be immediate, so no optimiser may fold it away. *)
  | Both -> item (definition "both" ["(m : " ^ t ^ ")"; "(n : " ^ t ^ ")"] (text "small m && small n"))
  | Natural -> item (definition "natural" ["(value : int)"] ~result:t (call (path Natural_model.Small_literal) ["value"]))

let implementation ~spell_type ~spell_value (model : Natural_model.t) =
  let t = spell_type model.target_type in
  let operations = routed model in
  let uses helper = List.exists (fun ({helpers; _}, _) ->
      List.mem helper helpers || (helper = Small && List.mem Both helpers)) operations in
  let helpers = List.filter uses [Small; Value; Both; Natural] in
  documentation ^ "\n" ^ signature ~spell_type model ^ " = struct\n" ^
  "  (* Zarith-style naturals: a natural fits in an [int] exactly when it is\n     \
   held unboxed, as that [int]. *)\n" ^
  let path role = spell_value (Graded.Internal_error.expected "a role of a hybrid natural model" (Natural_model.path model role)) in
  body (List.map (helper t path) helpers @ List.concat_map (fun ({items; _}, path) -> items (spell_value path)) operations)
  ^ "\nend"

let assumption =
  "The natural model's type holds every natural that fits an int as that int itself, unboxed, and holds no other value unboxed; " ^
  module_name ^ " computes on such naturals natively where the result cannot overflow and otherwise calls the model's own operations"
