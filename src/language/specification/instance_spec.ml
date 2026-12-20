[@@@warning "+4"]

(** An instance presentation, before any logical declaration. Constructing
    this value declares nothing and proves nothing. *)
type binding = { name : Ident.t; value : Kernel.term }

type t = {
  name : Ident.t;
  type_class : Ident.t;
  head : Kernel.simple_type;
  context : Kernel.term list;
  superclasses : binding list;
  methods : binding list;
}

let head_constructor spec =
  if Kernel.is_type_variable spec.head then None
  else Some (fst (Syntax.destruct_type spec.head))

let check spec =
  let constructor, arguments = match head_constructor spec with
    | Some constructor -> constructor, snd (Syntax.destruct_type spec.head)
    | None ->
        if spec.context = [] then
          Refusal.refuse "instance: a variable-head instance requires a class context";
        List.iter (fun dictionary ->
            (* A variable-head context must constrain the head. *)
            match[@warning "-4"] Kernel.type_of dictionary with
            | Kernel.Type_application (_, [carrier], _) when Kernel.type_equal carrier spec.head -> ()
            | _ -> Refusal.refuse "instance: a variable-head context must constrain the head variable")
          spec.context;
        "the generic head", [] in
  (* An instance is found again at its head constructor applied to distinct
     type variables, or at the one closed type it is declared at. *)
  if arguments <> [] && Kernel.type_variables spec.head = [] then begin
    if spec.context <> [] then Refusal.refuse ("instance: an instance at a closed type takes no class context")
  end else begin
    List.iter
      (fun argument ->
        if not (Kernel.is_type_variable argument) then
          Refusal.refuse
            ("instance: " ^ constructor ^ " is applied to a compound type and to a type variable, \
              so the instance could not be found again"))
      arguments;
    let variables = List.map Syntax.destruct_type_variable arguments in
    if List.length (List.sort_uniq String.compare variables) <> List.length variables then
      Refusal.refuse ("instance: " ^ constructor ^ " is applied to a repeated type variable")
  end;
  List.iter
    (fun dictionary ->
      if not (Kernel.is_variable dictionary) then
        Refusal.refuse "instance: the context must consist of variables")
    spec.context;
  let names = List.map (fun d -> fst (Syntax.destruct_variable d)) spec.context in
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    Refusal.refuse "instance: the context variables must be distinct";
  let bound = List.map (fun (b : binding) -> Ident.to_string b.name) (spec.superclasses @ spec.methods) in
  if List.length (List.sort_uniq String.compare bound) <> List.length bound then
    Refusal.refuse "instance: a method or superclass is bound twice"

(* The Greek letters a dictionary's name spells by a Latin one: [α] is
   [a], [β] is [b], and so on in order, skipping [λ] and [ς]. The order fixes
   dictionaries' names, so it is kept apart from the letters the printer
   names type variables by ({!Notation.greek}). *)
let spelled_letters =
  [ "\u{03B1}"; "\u{03B2}"; "\u{03B3}"; "\u{03B4}"; "\u{03B5}"; "\u{03B6}"; "\u{03B7}";
    "\u{03B8}"; "\u{03B9}"; "\u{03BA}"; "\u{03BC}"; "\u{03BD}"; "\u{03BE}"; "\u{03BF}";
    "\u{03C0}"; "\u{03C1}"; "\u{03C3}"; "\u{03C4}"; "\u{03C5}"; "\u{03C6}"; "\u{03C7}";
    "\u{03C8}"; "\u{03C9}" ]

(* A Greek letter lexes as a type variable, so the type variable is spelled
   by its position among {!spelled_letters}. *)
let ascii_variable name =
  let rec position i = function
    | [] -> None
    | letter :: rest -> if letter = name then Some i else position (i + 1) rest in
  let identifier = name <> ""
    && String.for_all (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) name in
  match position 0 spelled_letters with
  | Some i -> String.make 1 (Char.chr (Char.code 'a' + i))
  | None when identifier ->
      let letter = String.length name = 1 && name.[0] >= 'a' && name.[0] < Char.chr (Char.code 'a' + List.length spelled_letters) in
      if letter || String.starts_with ~prefix:"t_" name then "t_" ^ name else name
  | None -> "t_" ^ String.concat ""
      (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.init (String.length name) (String.get name)))

let dictionary_name ~type_class variable = Ident.basename type_class ^ "_" ^ ascii_variable variable

let default_name scope ~type_class ~head ~context =
  let rec constructors = function
    | Kernel.Type_application ({name; _}, arguments, _) ->
        Ident.basename (Ident.of_string name) :: List.concat_map constructors arguments
    | Kernel.Type_variable _ -> [] in
  let suffix = match head with
    | Kernel.Type_application (_, _ :: _, _) when Kernel.type_variables head = [] -> String.concat "_" (constructors head)
    | Kernel.Type_application ({name; _}, _, _) -> Ident.basename (Ident.of_string name)
    | Kernel.Type_variable _ ->
        let sources = List.sort_uniq String.compare (List.map Ident.basename context) in
        if sources = [] then Refusal.refuse "a variable-head instance requires a class context";
        "of_" ^ String.concat "_" sources in
  Namespace.qualify scope (Ident.make [Ident.basename type_class ^ "_" ^ suffix])
