[@@@warning "+4"]

open Graded
open Kernel
open Syntax

type origin = {label : string; source : Source.range option}
type entry = {constant : term; equations : thm list; terms : term list; origin : origin}
type t = {name : string; entries : entry list}
type instance = {bundle : string; constant : term; equations : thm list; terms : term list; origin : origin}
module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)
type selection = (string * entry) Symbols.t
exception Refused of Problem.t

let problem origin code message = Problem.make ?primary:origin.source code message
let[@warning "-4"] symbol = function Constant (symbol, _) -> symbol | _ -> invalid_arg "code equation selection requires a constant"
(* A source is a constant, or a constant applied to closed leading
   arguments such as a dictionary prefix; an equation's arguments are those
   after the source's own. *)
let source_arguments source left =
  let head, fixed = strip_applications source and actual, arguments = strip_applications left in
  let rec drop fixed arguments = match fixed, arguments with
    | [], remaining -> Some remaining
    | expected :: fixed, argument :: arguments when term_equal expected argument -> drop fixed arguments
    | _ -> None in
  if term_equal head actual then drop fixed arguments else None
let source_constant source =
  let head, fixed = strip_applications source in
  is_constant head && List.for_all (fun argument -> List.is_empty (free_variables argument)) fixed

let entry signature ~constant ~equations ~origin =
  let refuse code message = raise (Refused (problem origin code message)) in
  try
    if String.equal (String.trim origin.label) "" then refuse Problem.EquationOrigin "code equations need a provenance label";
    if not (source_constant constant) || not (Signature.admits_term signature constant) then
      refuse Problem.EquationSource "code equations require an actual constant, or one applied to closed leading arguments, in this signature";
    if List.is_empty equations then refuse Problem.EquationEmpty "a code implementation needs at least one checked equation";
    let rec terms proposition =
      if is_forall proposition then terms (snd (destruct_forall proposition))
      else if is_conjunction proposition then
        let first, second = destruct_conjunction proposition in terms first @ terms second
      else if is_implication proposition then
        refuse Problem.EquationCondition "logical side conditions are not executable Boolean guards"
      else if is_equation proposition then
        match source_arguments constant (left_side proposition) with
        | None -> refuse Problem.EquationHead "a code equation does not have the selected actual typed constant at its head"
        | Some arguments -> right_side proposition :: arguments
      else refuse Problem.EquationShape "expected universally quantified code equations" in
    let all_terms = List.concat_map (fun theorem ->
        if not (Signature.admits signature theorem) then refuse Problem.EquationSignature "a code equation belongs to another signature";
        if not (List.is_empty (hypotheses theorem)) || not (List.is_empty (context theorem)) then
          refuse Problem.EquationOpen "a code equation has undischarged hypotheses or variable context";
        terms (conclusion theorem)) equations in
    Ok {constant; equations; terms = all_terms; origin}
  with Refused problem -> Error [problem]

let presentation ?control ?(context = []) (syntax : Syntax_context.t) (entry : entry) =
  let control = Search_control.resolve control in
  let refuse code message = raise (Refused (problem entry.origin code message)) in
  Search_control.observe control @@ fun () -> try
    if not (Signature.admits_term syntax.signature entry.constant) then
      refuse Problem.EquationSignature "selected implementation belongs to another signature";
    List.iter (fun theorem -> Search_control.step control;
        if not (Signature.admits syntax.signature theorem) then
          refuse Problem.EquationSignature "selected equation belongs to another signature") entry.equations;
    let rec pattern term =
      Search_control.step control;
      (* A pattern is a variable, or a datatype constructor or a codata
         view's constructor, such as a lazy list's [Done], applied to
         patterns; any other pattern is refused. *)
      match[@warning "-4"] term with
      | Variable _ -> Match_spec.Variable (destruct_variable term)
      | _ ->
          let constructor, arguments = strip_applications term in
          match constructor with
          | Constant (symbol, _) when Syntax_context.is_constructor syntax symbol.name ->
              Match_spec.Constructor (constructor, List.map pattern arguments)
          | _ -> refuse Problem.EquationPattern "selected equation arguments must be variables or declared datatype or codata view constructor patterns" in
    let rec clauses found = function
      | [] -> List.rev found
      | proposition :: pending ->
          Search_control.step control;
          if is_forall proposition then clauses found (snd (destruct_forall proposition) :: pending)
          else if is_conjunction proposition then
            let first, second = destruct_conjunction proposition in clauses found (first :: second :: pending)
          else if is_equation proposition then begin
            let arguments = match source_arguments entry.constant (left_side proposition) with
              | Some arguments -> arguments
              | None -> refuse Problem.EquationHead "selected equation has a different actual typed source head" in
            if List.length arguments > 1024 then refuse Problem.Arity "selected equation presentation exceeds 1024 parameters";
            let clause = {Match_spec.arguments = List.map pattern arguments; guard = None; body = right_side proposition} in
            clauses (clause :: found) pending
          end else refuse Problem.EquationShape "selected equation presentation requires unconditional equations" in
    let clauses = clauses [] (List.map conclusion entry.equations) in
    if List.length clauses > 4096 then refuse Problem.PresentationLimit "selected equation presentation exceeds 4096 clauses";
    let name = Ident.of_string (Syntax.symbol_of_constant (fst (strip_applications entry.constant))).name in
    let presentation = {Match_spec.name; signature = type_of entry.constant; clauses; context} in
    (try Match_validate.validate syntax presentation
     with Refusal.Refused {reason = message; _} -> refuse Problem.EquationPresentation message);
    Ok presentation
  with Refused problem -> Error [problem]

let name bundle = bundle.name
let entries bundle = bundle.entries
let conflict previous origin message =
  Problem.make ?primary:origin.source
    ~related:(Option.to_list (Option.map (fun source -> source, "previous selection: " ^ previous.label) previous.source))
    Problem.EquationConflict message
let make ~name entries =
  if String.equal (String.trim name) "" then Error [Problem.make Problem.EquationBundle "a code bundle needs a name"] else
  let seen = ref Symbols.empty and problems = ref [] in
  List.iter (fun (entry : entry) ->
      let key = symbol entry.constant in
      match Symbols.find_opt key !seen with
      | None -> seen := Symbols.add key entry !seen
      | Some previous -> problems := conflict previous.origin entry.origin
          ("bundle " ^ name ^ " selects " ^ key.name ^ " more than once") :: !problems) entries;
  if List.is_empty !problems then Ok {name; entries} else Error (List.rev !problems)
let of_facts ?source ~name theory ~constant:written ~facts =
  let refuse code message = raise (Refused (Problem.make ?primary:source code message)) in
  try
    let signature = Theory.signature theory in
    let canonical = try Namespace.resolve (Theory.scope theory) ~exists:(fun name ->
        Option.is_some (constant_type_opt signature name)) (Ident.of_string written)
      with Refusal.Refused {reason = message; _} -> refuse Problem.EquationSource message in
    let constant = match canonical with
      | None -> refuse Problem.EquationSource ("unknown code-equation constant " ^ written ^ Theory.hidden_note theory (Ident.of_string written))
      | Some name -> make_constant signature (Ident.to_string name, []) in
    let seen = Hashtbl.create 8 in
    let resolved = List.map (fun written ->
        let fact = match Theory.resolve_fact theory (Ident.of_string written) with
          | Some fact -> fact
          | None -> refuse Problem.EquationFact (Theory.unknown_fact theory (Ident.of_string written)) in
        let name = Ident.to_string fact.name in
        if Hashtbl.mem seen name then refuse Problem.EquationFact ("code-equation fact selected more than once: " ^ name);
        Hashtbl.add seen name ();
        fact) facts in
    let origin = {label = String.concat ", " (List.map (fun (fact : Theory.fact) -> Ident.to_string fact.name) resolved);
                  source = match source with
                    | None -> List.find_map (fun (fact : Theory.fact) -> List.nth_opt fact.origins 0) resolved
                    | selected -> selected} in
    match entry signature ~constant ~equations:(List.concat_map (fun (fact : Theory.fact) -> fact.theorems) resolved) ~origin with
    | Error problems -> Error problems | Ok entry -> make ~name [entry]
  with Refused problem -> Error [problem]
let empty = Symbols.empty
let select bundles =
  let names = Hashtbl.create 8 and selected = ref empty and problems = ref [] in
  List.iter (fun bundle ->
      if Hashtbl.mem names bundle.name then problems := Problem.make Problem.EquationConflict
          ("code bundle selected more than once: " ^ bundle.name) :: !problems;
      Hashtbl.replace names bundle.name ();
      List.iter (fun (entry : entry) ->
          let key = symbol entry.constant in
          match Symbols.find_opt key !selected with
          | None -> selected := Symbols.add key (bundle.name, entry) !selected
          | Some (previous_bundle, previous) -> problems := conflict previous.origin entry.origin
              ("bundles " ^ previous_bundle ^ " and " ^ bundle.name ^ " both select " ^ key.name) :: !problems) bundle.entries) bundles;
  if List.is_empty !problems then Ok !selected else Error (List.rev !problems)

let resolve signature (selection : selection) constant =
  match Symbols.find_opt (symbol constant) selection with
  | None -> Ok None
  | Some (bundle, entry) ->
      let refuse code message = raise (Refused (problem entry.origin code message)) in
      try
        if not (Signature.admits_term signature constant) then refuse Problem.EquationSignature "requested constant belongs to another signature";
        let substitution = match type_match_opt (type_of entry.constant) (type_of constant) []
          with Some shape -> shape | None -> refuse Problem.EquationInstance "selected code equation scheme does not cover the requested type instance" in
        if not (term_equal (instantiate substitution entry.constant) constant) then
          refuse Problem.EquationInstance "selected code equations do not instantiate to the requested actual constant";
        let equations = List.map (instantiate_type_variables substitution) entry.equations in
        if not (List.for_all (Signature.admits signature) equations) then
          refuse Problem.EquationSignature "selected code equations belong to another signature";
        Ok (Some {bundle; constant; equations; terms = List.map (instantiate substitution) entry.terms; origin = entry.origin})
      with Refused problem -> Error [problem]
