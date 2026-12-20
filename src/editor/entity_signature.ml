[@@@warning "+4"]

(** Declaration signatures; see the interface. *)
open Graded

module View = Theory.Presentation

type part = Text of string | Display of string * Parser.occurrence list | Grade of World.t

let options theory = Printer.options (View.syntax theory)

let display (text, occurrences) = Display (text, occurrences)

let constant theory canonical =
  let syntax = View.syntax theory in
  let typed ty = [Text (canonical ^ " : "); display (Printer.annotated_type_in (options theory) (View.scope theory) ty)] in
  match Term_alias.find canonical syntax.aliases with
  | Some value ->
      let expansion = Printer.options {syntax with aliases = Term_alias.empty} in
      Some (typed (Kernel.type_of value)
            @ [Text "\n// Expands to "; display (Printer.annotated_term_in expansion (View.scope theory) value)])
  | None -> Option.map typed (Kernel.constant_type_opt (View.signature theory) canonical)

(* A statement's fact is introduced by the keyword it was written with, such
   as [theorem], which ranks it among the theory's results. *)
let shown_statement_bytes = 4096

(* Statements are printed in turn while their displays fit within
   [shown_statement_bytes], the first always, so that a fact a package
   generates with many statements, or with statements that grow with the
   number of a datatype's constructors, costs no more to print and read
   back than a signature a reader can take in. *)
let fact theory (fact : Theory.fact) =
  let print theorem =
    Printer.annotated_term_in {(options theory) with fixed = Kernel.context theorem} (View.scope theory) (Kernel.conclusion theorem) in
  let rec shown index bytes = function
    | [] -> []
    | theorem :: rest ->
        let ((text, _) as statement) = print theorem in
        if index > 0 && bytes + String.length text > shown_statement_bytes then
          let count = List.length rest + 1 in
          [Text "\n"; Text (Printf.sprintf "// and %d more statement%s, not shown" count (if count = 1 then "" else "s"))]
        else
          (if index = 0 then [] else [Text "\n"])
          @ [display statement; Grade (Kernel.grade theorem)] @ shown (index + 1) (bytes + String.length text) rest in
  let statements = shown 0 0 fact.theorems in
  if View.is_rule_set_name theory fact.name then
    let count = List.length fact.theorems in
    Text (Printf.sprintf "ruleset %s (%d member%s)" (Ident.to_string fact.name) count (if count = 1 then "" else "s"))
    :: (if statements = [] then [] else Text "\n" :: statements)
  else
  match View.keyword theory {kind = Fact; name = fact.name} with
  | Some keyword when List.mem keyword Keywords.statements ->
      Text (keyword ^ " " ^ Ident.to_string fact.name ^ ":\n  ")
      (* Only a line break needs indenting. *)
      :: List.map (function Text "\n" -> Text "\n  " | (Text _ | Display _ | Grade _) as part -> part) statements
  | _ -> statements

let notation theory canonical =
  match Pattern_alias.find canonical (View.syntax theory).patterns with
  | Some alias -> [Text(Source.slice alias.range)]
  | None -> match Notation.find (View.syntax theory).notation canonical with
    | Some {Mixfix.origin=Some origin;_} -> [Text(Source.slice origin)]
    | Some notation when Option.is_some (Notation.find Logical_syntax.initial.notation (Ident.to_string notation.name)) ->
        [Text("notation " ^ canonical ^ ", part of the logic's own syntax")]
    | Some _ | None -> [Text("notation " ^ canonical)]

let alias_expansion theory canonical arguments =
  match Type_alias.find canonical (View.syntax theory).type_aliases with
  | None -> None
  | Some entry ->
      let expansion = Type_alias.instantiate entry arguments in
      let options = {(options theory) with expand_aliases=true} in
      Some (Printer.annotated_type_in options (View.scope theory) expansion)

let type_alias theory canonical =
  match Type_alias.find canonical (View.syntax theory).type_aliases with
  | None -> None
  | Some entry ->
      let arguments = List.map Kernel.make_type_variable entry.parameters in
      Some [Text ("alias " ^ canonical ^
                  String.concat "" (List.map (fun parameter -> " " ^ parameter) entry.parameters) ^ " = ");
            display (Option.get (alias_expansion theory canonical arguments))]

let alias_occurrence theory canonical arguments =
  Option.bind (type_alias theory canonical) (fun declaration ->
      Option.map (fun expansion -> declaration @ [Text "\n// Expands to "; display expansion])
        (alias_expansion theory canonical arguments))

let codata theory canonical =
  let entry = List.find_opt (fun (name, _) -> Ident.to_string name = canonical)
      (Codata_registry.entries (View.syntax theory).codata) in
  Option.map (fun (_, (entry : Codata_registry.t)) ->
    (* Only a type application has parameters. *)
    let[@warning "-4"] parameters = match entry.ty with Kernel.Type_application (_, arguments, _) -> arguments | _ -> [] in
    let header = "codata " ^ canonical ^ String.concat "" (List.map (fun ty ->
        " " ^ Printer.string_of_type (options theory) ty) parameters) ^ " where" in
    Text header :: List.concat (List.mapi (fun i (observation : Codata_registry.observation) ->
      let _,result = Syntax.destruct_function_type (Kernel.type_of observation.constant) in
      [Text ((if i = 0 then "\n  " else ",\n  ") ^ Ident.basename observation.name ^ " : ");
       display (Printer.annotated_type_in (options theory) (View.scope theory) result)]) entry.observations)) entry

let describe theory (entity : Documentation.entity) =
  let canonical = Ident.to_string entity.name in
  match entity.kind with
  | Constant -> constant theory canonical
  | Fact -> Option.map (fact theory) (try View.find_fact theory entity.name with Refusal.Refused _ -> None)
  | Notation -> Some (notation theory canonical)
  | Type -> (match type_alias theory canonical with
      | Some description -> Some description
      | None -> (match codata theory canonical with
          | Some description -> Some description
          | None -> Some [Text ("type " ^ canonical)]))
  | Class -> Some [Text ("class " ^ canonical)]
  | Rule_set ->
      Option.map (fact theory) (List.find_opt (fun (set : Theory.fact) -> Ident.equal set.name entity.name) (View.rule_sets theory))
  | Theory | Bundle | Locale | Interpretation | Module | Method | Mapping | Derivation | Registration | Reflection ->
      Some [Text (Documentation.kind_name entity.kind ^ " " ^ canonical)]

let describe_view = describe
let alias_expansion_view = alias_expansion

let constant theory = constant (View.of_theory theory)
let fact theory = fact (View.of_theory theory)
let notation theory = notation (View.of_theory theory)
let describe theory = describe_view (View.of_theory theory)
let type_alias theory = type_alias (View.of_theory theory)
let alias_expansion theory = alias_expansion_view (View.of_theory theory)
let alias_occurrence theory = alias_occurrence (View.of_theory theory)

let text parts = String.concat "" (List.map (function
    | Text text | Display (text, _) -> text
    | Grade world -> "  [" ^ World_name.name world ^ "]") parts)
