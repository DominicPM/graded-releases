[@@@warning "+4"]

(** Datatype eliminators: the case-analysis combinator of a registered
    datatype, its notation, simplification rules and code. *)

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  eliminator : Datatype_registry.eliminator;
  branches : term list;
  opened : thm list;
}

let make ~combinator ~branches ~opened =
  { eliminator = Datatype_registry.eliminator ~combinator ~equations:(List.map (generalise_list branches) opened);
    branches; opened }

let name datatype = Generated_name.member "case" datatype

(* The letter a field is named by: a type variable's ASCII spelling, as [a]
   for [α], and otherwise the initial of the type constructor, the
   datatype's own for a recursive argument. *)
let initial ty =
  let letter name = match name.[0] with
    | 'a' .. 'z' | 'A' .. 'Z' as character -> String.make 1 (Char.lowercase_ascii character)
    | _ -> "x" in
  if is_type_variable ty then
    let name = destruct_type_variable ty in
    let rec position index = function
      | [] -> None
      | letter :: rest -> if letter = name then Some index else position (index + 1) rest in
    match position 0 Notation.greek with
    | Some index -> String.make 1 (Char.chr (Char.code 'a' + index))
    | None -> letter name
  else letter (Ident.basename (Ident.of_string (fst (destruct_type ty))))

(* The function for a constructor is named [if_] and the constructor, so
   that no name is a reserved word of the source or of a target language,
   whatever the constructor is called, nor the name of a constant. *)
let branch_names constructors =
  Constructor_name.prefixed "if_"
    (List.map (fun (constructor, _) -> Ident.basename (Ident.of_string constructor)) constructors)

let argument_names ~datatype ~branches ty arguments =
  Constructor_name.distinct ~taken:(Ident.basename datatype :: branches)
    (List.map (fun argument -> initial (Datatype_registry.argument_type ty argument)) arguments)

(** The variables of a constructor's arguments in declared order. *)
let argument_variables ~datatype ~branches ty arguments =
  List.map2 (fun name argument ->
      make_variable (name, Datatype_registry.argument_type ty argument))
    (argument_names ~datatype ~branches ty arguments) arguments

let specify environment ~datatype ~constructors ~ty ~recursion ~result_ty =
  let k = List.length constructors in
  let names = branch_names constructors in
  let arguments = List.map (fun (_, arguments) -> argument_variables ~datatype ~branches:names ty arguments) constructors in
  let branches = List.map2 (fun name args ->
      make_variable (name, List.fold_right (fun a range -> make_function_type (type_of a, range)) args result_ty))
      names arguments in
  let constructors = List.map snd constructors in
  let recursors, _ = strip_forall (conclusion recursion) in
  (* The recursion theorem's function for constructor [i] takes its
     arguments and then the results at its recursive and nested arguments. *)
  let ignoring i recursor =
    let args = Internal_error.nth arguments i in
    let children = List.length (List.filter (function
        | Datatype_registry.Rec | Nested _ -> true | Field _ -> false) (Internal_error.nth constructors i)) in
    let rec results index ty =
      if index > children then []
      else
        let domain, range = destruct_function_type ty in
        make_variable ("result" ^ string_of_int index, domain) :: results (index + 1) range in
    let after_args = List.fold_left (fun ty _ -> snd (destruct_function_type ty)) (type_of recursor) args in
    make_abstractions (args @ results 1 after_args, make_applications (Internal_error.nth branches i, args)) in
  let unique = beta_rule (specialise_list (List.mapi ignoring recursors) recursion) in
  let combinator_name = Ident.to_string (name datatype) in
  if declares_constant (Environment.signature environment) combinator_name then
    Refusal.refuse ("data: constant " ^ combinator_name ^ " is already declared");
  let specification = Environment.declare environment (fun signature ->
      new_specification signature combinator_name (Schemas.unique_skolem branches (generalise_list branches unique))) in
  (* Each equation quantifies the constructor's arguments under the names
     the recursion theorem gives them; they are renamed to their own. *)
  let opened = List.map2 rename_outer_universals arguments (conj_parts k (specialise_list branches specification)) in
  make ~combinator:(make_constant (Environment.signature environment) (combinator_name, [])) ~branches ~opened

let documentation ~datatype (eliminator : Datatype_registry.eliminator) =
  let short = Ident.basename datatype in
  (* Only a variable has a spelling. *)
  let[@warning "-4"] spelling = function
    | Variable { var_name = name; _ } -> name
    | Constant (symbol, _) -> Ident.basename (Ident.of_string symbol.name)
    | _ -> "…" in
  let rec written term =
    let head, arguments = strip_applications term in
    String.concat " " (spelling head :: List.map atom arguments)
  and atom term = if snd (strip_applications term) = [] then spelling term else "(" ^ written term ^ ")" in
  let equation theorem =
    let _, body = strip_forall (conclusion theorem) in
    let left, right = destruct_equation body in
    let _, arguments = strip_applications left in
    "- `" ^ short ^ ".case " ^ String.concat " " (List.map atom arguments) ^ " = " ^ written right ^ "`" in
  String.concat "\n" ([
      "Case analysis on `" ^ short ^ "`: given one function for each constructor, in declared order,";
      "it applies the function for a value's constructor to that constructor's arguments.";
      "";
    ] @ List.map equation eliminator.equations @ [
      "";
      "These are the equations `" ^ short ^ ".case.simps`, and a case expression over `" ^ short ^ "` is";
      "written with this function." ])

(** The eliminator's equations as the clauses of a definition by pattern
    matching, one for each constructor in declared order. *)
let presentation (datatype : Datatype_registry.t) (eliminator : Datatype_registry.eliminator) =
  let count = List.length datatype.constructors in
  let clause equation =
    let _, body = strip_forall (conclusion equation) in
    let left, right = destruct_equation body in
    let _, arguments = strip_applications left in
    let branches = List.filteri (fun index _ -> index < count) arguments in
    let constructor, fields = strip_applications (Internal_error.nth arguments count) in
    { Match_spec.arguments =
        List.map (fun branch -> Match_spec.Variable (destruct_variable branch)) branches
        @ [ Match_spec.Constructor (constructor, List.map (fun field -> Match_spec.Variable (destruct_variable field)) fields) ];
      guard = None; body = right } in
  let name, signature = destruct_constant eliminator.combinator in
  { Match_spec.name = Ident.of_string name; signature; clauses = List.map clause eliminator.equations; context = [] }

let register environment ~datatype (entry : Datatype_registry.t) { eliminator; branches; opened } =
  let constructors = List.map (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name) entry.constructors in
  (* Case expressions and patterns over the type compile to its eliminator,
     and print as case expressions. *)
  Environment.add_mixfixes environment
    [Mixfix.make ~name:(Generated_name.member "case_analysis" datatype) ~pattern:[] ~precedence:0
       ~expansion:(Mixfix.Cases (fst (destruct_constant eliminator.combinator), constructors)) ()];
  (* The equations [∀f₁ … f_k. case f₁ … f_k (C_i …) = f_i …] have a
     universal for each constructor, and are registered from the statements
     before they were generalised, without specialising them again: the
     rules [T.case.simps] makes, which deleting it removes. *)
  Environment.add_opened_simps environment branches opened;
  (* The eliminator is executable as a function defined by one equation for
     each constructor would be, so code generation reads it as it reads any
     other case analysis. *)
  Environment.register_code environment
    (Code_registry.make (Environment.signature environment)
       ~presentation:(presentation entry eliminator) ~equations:(list_conj eliminator.equations)
       ~kind:Code_registry.Plain ~witnesses:[])
