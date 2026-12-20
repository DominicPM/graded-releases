[@@@warning "+4"]

open Graded
open Kernel
open Syntax
type t = {control : Search_control.t; signature : signature; bound : World.t; theory : Theory.t;
          selection : Source_selection.t; dictionaries : Source_dictionary.t}
type receipt = {call : term; source : Source_selection.receipt;
                dictionaries : Source_dictionary.receipt list; entry : Equation_bundle.entry;
                view : string option; callbacks : Source_selection.receipt list}
let prefix theory term =
  let head, arguments = strip_applications term in
  (* Only a constant head can be taken apart here. *)
  match[@warning "-4"] head with
  | Constant (symbol, _) ->
      let count = List.length (Class_registry.dictionaries (Theory.syntax theory).classes symbol.name) in
      if count = 0 || List.length arguments < count then None else
      let fixed = List.filteri (fun index _ -> index < count) arguments
      and remaining = List.filteri (fun index _ -> index >= count) arguments in
      if List.for_all (fun dictionary -> List.is_empty (free_variables dictionary)) fixed
      then Some (make_applications (head, fixed), remaining) else None
  | _ -> None
let call receipt = receipt.call
let source receipt = receipt.source
let dictionaries receipt = receipt.dictionaries
let entry receipt = receipt.entry
let view receipt = receipt.view
let callbacks receipt = receipt.callbacks
let create ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty) ~contexts theory =
  let control = Search_control.resolve control in
  {control; signature = Theory.signature theory; bound = world; theory;
   selection = Source_selection.create ~control ~world ~implementations ~contexts theory;
   dictionaries = Source_dictionary.create ~control ~world ~contexts theory}
exception Refused of Problem.t list

(* Group closed interpreted aliases by their source head so discovering a
   dependency does not scan every alias for every term. *)
type views = (string, (string * term * term list) list) Hashtbl.t

let views ?control theory =
  let control = Search_control.resolve control in
  let index = Hashtbl.create 32 in
  List.iter (fun (name, value) ->
      Search_control.step control;
      let head, fixed = strip_applications value in
      (* Only a constant with fixed arguments is an alias. *)
      match[@warning "-4"] head with
      | Constant (symbol, _) when fixed <> [] && free_variables value = [] ->
          let previous = Option.value ~default:[] (Hashtbl.find_opt index symbol.name) in
          Hashtbl.replace index symbol.name ((name, head, fixed) :: previous)
      | _ -> ()) (Term_alias.bindings (Theory.syntax theory).aliases);
  let groups = Hashtbl.fold (fun name entries groups -> (name, entries) :: groups) index [] in
  List.iter (fun (name, entries) ->
      Hashtbl.replace index name (List.sort (fun (a, _, x) (b, _, y) ->
          Search_control.step control;
          match Int.compare (List.length y) (List.length x) with
          | 0 -> String.compare a b | n -> n) entries)) groups;
  index

let view_prefixes ?control index term =
  let control = Search_control.resolve control in
  let head, arguments = strip_applications term in
  (* Only a constant head can be taken apart here. *)
  match[@warning "-4"] head with
  | Constant (symbol, _) ->
      Option.value ~default:[] (Hashtbl.find_opt index symbol.name)
      |> List.filter_map (fun (name, expected, fixed) ->
          Search_control.step control;
          if not (term_equal head expected) then None else
          let rec remove fixed arguments =
            Search_control.step control;
            match fixed, arguments with
            | [], remaining -> Some remaining
            | first :: fixed, argument :: arguments when term_equal first argument -> remove fixed arguments
            | _ -> None in
          Option.map (fun remaining -> name, make_applications (head, fixed), remaining)
            (remove fixed arguments))
  | _ -> []

let fixed_parameters catalog ~view ~classes ~fixed ~visit ~refuse =
  let chosen = function Ok value -> value | Error problems -> raise (Refused problems) in
  let dictionary_values = List.filteri (fun index _ -> index < List.length classes) fixed in
  let callbacks = ref [] and locale_dictionaries = ref [] in
  (match view with None -> () | Some _ ->
      let parameters = List.filteri (fun index _ -> index >= List.length classes) fixed in
      let constructors = Datatype.datatypes (Environment.create (Theory.environment catalog.theory)) in
      (* A constructor application's fields are checked in turn, depth first
         and left to right, from a work list. *)
      let rec constructor_values = function
        | [] -> true
        | value :: pending ->
            visit ();
            let head, arguments = strip_applications value in
            (* Only a constant head can be taken apart here. *)
            match[@warning "-4"] head with
            | Constant (symbol, _) ->
                let constructor = List.exists (fun (_, (datatype : Datatype.t)) ->
                    Search_control.step catalog.control;
                    List.exists (fun (constructor : Datatype.constructor) ->
                        Search_control.step catalog.control;
                        match constructor.constant with
                        | Constant (candidate, _) -> symbol_equal candidate symbol
                            && List.length constructor.arguments = List.length arguments
                        | _ -> false) datatype.constructors) constructors in
                if constructor then constructor_values (arguments @ pending) else
                let admitted = match value with
                  | Constant (_, Type_application (operator, _, _))
                    when symbol_equal operator function_symbol ->
                      let selected = chosen (Source_selection.resolve catalog.selection value) in
                      callbacks := selected :: !callbacks; true
                  | _ ->
                      (match Source_dictionary.admit catalog.dictionaries value with
                       | Ok receipt -> locale_dictionaries := receipt :: !locale_dictionaries; true
                       | Error _ -> false) in
                admitted && constructor_values pending
            | _ -> false in
      if not (constructor_values parameters) then
        refuse "locale parameters require registered dictionaries, constructor values or selected named functions");
  let dictionaries = List.map (fun value -> chosen (Source_dictionary.admit catalog.dictionaries value)) dictionary_values
      @ List.rev !locale_dictionaries in
  dictionaries, List.rev !callbacks

let specialise_call catalog ~view call =
  Search_control.observe catalog.control @@ fun () ->
  let origin = ref None and reference = ref "source call" in
  let refuse message = raise (Refused [Problem.make ?primary:!origin Problem.Specialisation
      (message ^ ": " ^ !reference)]) in
  let chosen = function Ok value -> value | Error problems -> raise (Refused problems) in
  try
    let visit () = Search_control.step catalog.control in
    Retained_size.charge catalog.control [call];
    let helper, fixed = strip_applications call in
    (match[@warning "-4"] helper with Constant _ -> reference := Graded_wire.Json.encode (Symbol_reference.json helper) | _ -> ());
    let source = chosen (Source_selection.resolve catalog.selection helper) in
    let declaring = Option.value ~default:catalog.theory source.context in
    origin := source.origin.source;
    let name = Syntax.symbol_of_constant helper in
    let classes = Type_class.dictionaries (Environment.create (Theory.environment declaring))
        (Ident.of_string name.name) in
    if classes <> source.dictionary_classes ||
       (match view with None -> classes = [] || List.length fixed <> List.length classes
        | Some _ -> List.length fixed <= List.length classes) then
      refuse "specialisation requires the actual declared dictionary prefix and selected parameters";
    if not (List.for_all (fun value -> Signature.admits_term catalog.signature value
        && List.is_empty (free_variables value) && World.leq (term_support value) catalog.bound) fixed) then
      refuse "specialisation parameters must be closed in the selected signature and world";
    let dictionaries, callbacks = fixed_parameters catalog ~view ~classes ~fixed ~visit ~refuse in
    let rec signature classes ty = match classes with
      | [] -> ty
      | class_name :: rest ->
          Search_control.step catalog.control;
          let domain, range = destruct_function_type ty in
          let declared = match Theory.find_type_class declaring class_name with
            | Some declared -> declared
            | None -> refuse ("unknown class " ^ Ident.to_string class_name) in
          ignore (type_match declared.ty domain []);
          signature rest range in
    ignore (signature classes (type_of helper));
    let remaining_type = type_of call in
    let first_order ty =
      let rec types = function
        | [] -> true
        | ty :: pending ->
            visit ();
            match ty with
            | Type_variable _ -> types pending
            | Type_application (symbol, _, _) when symbol_equal symbol function_symbol || type_equal ty prop_type -> false
            | Type_application (_, arguments, _) -> types (arguments @ pending) in
      types [ty] in
    let rec callable ty =
      visit ();
      (* Only a function type has a result to descend into. *)
      match[@warning "-4"] ty with
      | Type_application (symbol, [domain; range], _) when symbol_equal symbol function_symbol ->
          first_order domain && callable range
      | _ -> first_order ty in
    (* A value of a datatype, such as a tuple or a claim, may hold
       functions among its fields; it is passed or returned as it is, not
       called. *)
    let data ty =
      let rec propositional = function
        | [] -> false
        | ty :: pending ->
            visit ();
            match ty with
            | Type_variable _ -> propositional pending
            | Type_application (_, arguments, _) -> type_equal ty prop_type || propositional (arguments @ pending) in
      (match[@warning "-4"] ty with
       | Type_application (symbol, _, _) -> not (symbol_equal symbol function_symbol)
       | _ -> true) && not (propositional [ty]) in
    let has_callback = ref false in
    let rec arity count ty =
      visit ();
      if count > 1024 then raise (Search_control.Resource_limit "dictionary helper exceeds 1024 parameters");
      (* Only a function type has a result to descend into. *)
      match[@warning "-4"] ty with
      | Type_application (symbol, [domain; range], _) when symbol_equal symbol function_symbol ->
          if not (data domain) then (
            if not (callable domain) then
              refuse "helper inputs must be first-order callables or values of datatypes, which may hold functions";
            has_callback := true);
          arity (count + 1) range
      | _ -> if not (data ty) then refuse "helper results must be values of datatypes, which may hold functions"; count in
    let trailing = arity 0 remaining_type in
    let original = match source.equations with
      | [theorem] ->
          Retained_size.charge catalog.control [conclusion theorem];
          Rewrite.types_apart_from [call] theorem
      | _ -> refuse "helper specialisation requires one selected equation" in
    let rec body term = if is_forall term then body (snd (destruct_forall term)) else term in
    let head, _ = strip_applications (left_side (body (conclusion original))) in
    let original = instantiate_type_variables (type_match (type_of head) (type_of helper) []) original in
    let quantified, equation = Logic.specialise_all_variables [call] original in
    let left, right = destruct_equation (conclusion equation) in
    let head, arguments = strip_applications left in
    let rec no_self = function
      | [] -> ()
      | term :: pending ->
          visit ();
          (* Only the helper itself is a self reference; anything else is scanned. *)
          match[@warning "-4"] term with
          | Constant (symbol, _) when symbol_equal name symbol -> refuse "selected helper equation refers to its own declaration"
          | Application (f, x, _) -> no_self (f :: x :: pending)
          | Abstraction (_, body, _) -> no_self (body :: pending)
          | _ -> no_self pending in
    (* Reject original self-use before beta can erase a strict-call argument. *)
    no_self [right];
    let total = List.length fixed + trailing in
    if !has_callback && List.length arguments <> total then
      refuse "callable helpers require an already saturated equation";
    if not (term_equal head helper) || List.length arguments > total
       || not (List.for_all is_variable arguments)
       || List.length (List.sort_uniq term_compare arguments) <> List.length arguments
       || List.length quantified <> List.length arguments
       || not (List.for_all (fun variable -> List.exists (term_equal variable) arguments) quantified) then
      refuse "selected helper equation needs distinct variable arguments and no extra binders";
    let rec saturate remaining ty arguments equation =
      visit ();
      if remaining = 0 then arguments, equation else
      let domain, range = destruct_function_type ty in
      let argument = variant (call :: conclusion equation :: arguments) (make_variable ("argument", domain)) in
      saturate (remaining - 1) range (arguments @ [argument]) (Conversion.apply_to_theorem equation argument) in
    let arguments, equation = saturate (total - List.length arguments) (type_of left) arguments equation in
    let equation = if !has_callback then equation else
      let normalise = Conversion.redepth_conversion ~control:catalog.control Conversion.beta_conversion in
      Conversion.conversion_rule (Conversion.operand_conversion normalise) equation in
    no_self [right_side (conclusion equation)];
    let prefix = List.filteri (fun index _ -> index < List.length fixed) arguments
    and remaining = List.filteri (fun index _ -> index >= List.length fixed) arguments in
    let substitution = List.map2 (fun value variable -> value, to_variable variable) fixed prefix in
    let equation = instantiate_variables ~context:(Context.of_terms remaining) substitution equation |> Logic.generalise_list remaining in
    no_self [right_side (conclusion (Logic.specialise_all equation))];
    if not (World.leq (grade equation) catalog.bound) then refuse "specialised source equation exceeds the selected world";
    let entry = chosen (Equation_bundle.entry catalog.signature ~constant:helper ~equations:[equation] ~origin:source.origin) in
    Ok {call; source; dictionaries; entry; view; callbacks}
  with Refused problems -> Error problems
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary:!origin Problem.Specialisation message]

(* Substitute a registered dictionary into each selected pattern equation.
   No body reduction is performed; recursive execution still needs a separate
   structural-recursion receipt. *)
let specialise_patterns catalog ~view call =
  Search_control.observe catalog.control @@ fun () ->
  let refuse message = raise (Refused [Problem.make Problem.Specialisation message]) in
  let chosen = function Ok value -> value | Error problems -> raise (Refused problems) in
  try
    let visit () = Search_control.step catalog.control in
    let helper, fixed = strip_applications call in
    let[@warning "-4"] symbol = match helper with Constant (symbol, _) -> symbol | _ -> refuse "pattern source must be a constant" in
    let source = chosen (Source_selection.resolve catalog.selection helper) in
    let declaring = Option.value ~default:catalog.theory source.context in
    let classes = Type_class.dictionaries (Environment.create (Theory.environment declaring))
        (Ident.of_string symbol.name) in
    if classes <> source.dictionary_classes ||
       (match view with None -> classes = [] || List.length fixed <> List.length classes
        | Some _ -> List.length fixed <= List.length classes) then
      refuse "pattern specialisation requires the declared dictionary prefix and selected parameters";
    if not (List.for_all (fun value -> Signature.admits_term catalog.signature value
        && List.is_empty (free_variables value) && World.leq (term_support value) catalog.bound) fixed) then
      refuse "pattern dictionary values must be closed in the selected signature and world";
    let dictionaries, callbacks = fixed_parameters catalog ~view ~classes ~fixed ~visit ~refuse in
    let rec check_classes classes ty = match classes with
      | [] -> ()
      | class_name :: rest ->
          visit ();
          let domain, range = destruct_function_type ty in
          let declared = match Theory.find_type_class declaring class_name with
            | Some declared -> declared
            | None -> refuse ("unknown class " ^ Ident.to_string class_name) in
          ignore (type_match declared.ty domain []);
          check_classes rest range in
    check_classes classes (type_of helper);
    (* Each pending conjunct carries the groups of variables specialised on
       the way to it, outermost first, to generalise its equation again. *)
    let rec clauses found = function
      | [] -> List.rev found
      | (groups, theorem) :: pending ->
          visit ();
          let proposition = conclusion theorem in
          if is_forall proposition then
            let variables, theorem = Logic.specialise_all_variables [call] theorem in
            clauses found ((groups @ [variables], theorem) :: pending)
          else if is_conjunction proposition then
            clauses found ((groups, Logic.left_conjunct theorem) :: (groups, Logic.right_conjunct theorem) :: pending)
          else if is_equation proposition then
            clauses (List.fold_right Logic.generalise_list groups theorem :: found) pending
          else refuse "expected unconditional pattern equations" in
    let clauses = List.concat_map (fun theorem ->
        clauses [] [[], Rewrite.types_apart_from [call] theorem]) source.equations in
    (* A single equation over variables alone is specialised by its
       call; one matching a pattern, such as a tuple, is a pattern family. *)
    let matching theorem =
      let rec body term = if is_forall term then body (snd (destruct_forall term)) else term in
      let _, arguments = strip_applications (left_side (body (conclusion theorem))) in
      List.exists (fun argument -> not (is_variable argument)) arguments in
    if (match clauses with [] -> true | [clause] -> not (matching clause) | _ -> false) && Option.is_none view then
      refuse "pattern specialisation requires multiple equations or a pattern";
    let equations = List.map (fun theorem ->
        let rec body term =
          visit ();
          if is_forall term then body (snd (destruct_forall term)) else term in
        let head, _ = strip_applications (left_side (body (conclusion theorem))) in
        let theorem = instantiate_type_variables (type_match (type_of head) (type_of helper) []) theorem in
        let variables, equation = Logic.specialise_all_variables [call] theorem in
        let left, right = destruct_equation (conclusion equation) in
        let head, arguments = strip_applications left in
        if not (term_equal head helper) || List.length arguments < List.length fixed then
          refuse "pattern equation has a different source head";
        let prefix = List.filteri (fun index _ -> index < List.length fixed) arguments
        and patterns = List.filteri (fun index _ -> index >= List.length fixed) arguments in
        if not (List.for_all is_variable prefix) ||
           List.length (List.sort_uniq term_compare prefix) <> List.length prefix then
          refuse "pattern equation needs distinct dictionary variables";
        let pattern_variables = List.concat_map free_variables patterns |> List.sort_uniq term_compare in
        let remaining = List.filter (fun variable -> not (List.exists (term_equal variable) prefix)) variables in
        if List.length remaining <> List.length pattern_variables ||
           not (List.for_all (fun variable -> List.exists (term_equal variable) pattern_variables) remaining) ||
           not (List.for_all (fun variable -> List.exists (term_equal variable) variables) prefix) ||
           List.exists (fun variable -> List.exists (term_equal variable) pattern_variables) prefix then
          refuse "pattern equation has extra or shared quantified variables";
        (* Recursive calls must preserve this exact dictionary and be saturated;
           otherwise a selected instance cannot authorize their execution. *)
        let rec mentions_self = function
          | [] -> false
          | term :: pending ->
              visit ();
              match term with
              | Constant (candidate, _) -> symbol_equal candidate symbol || mentions_self pending
              | Application (f, x, _) -> mentions_self (f :: x :: pending)
              | Abstraction (_, body, _) -> mentions_self (body :: pending)
              | Variable _ -> mentions_self pending in
        let inspect expected term =
          let rec terms = function
            | [] -> ()
            | term :: pending ->
                visit ();
                (* Only a beta-redex mentioning the helper is refused. *)
                (match[@warning "-4"] term with
                 | Application (Abstraction _, _, _) when mentions_self [term] ->
                     refuse "recursive calls inside beta redexes require strict evaluation evidence"
                 | _ -> ());
                let head, operands = strip_applications term in
                (* Only this constant is the helper. *)
                match[@warning "-4"] head with
                | Constant (candidate, _) when symbol_equal candidate symbol ->
                    if not (term_equal head helper) || List.length operands <> List.length arguments ||
                       not (List.for_all2 term_equal expected
                         (List.filteri (fun index _ -> index < List.length expected) operands)) then
                      refuse "recursive call changes the selected dictionary or is unsaturated";
                    terms (operands @ pending)
                | _ -> match term with
                    | Application (f, x, _) -> terms (f :: x :: pending)
                    | Abstraction (_, body, _) -> terms (body :: pending)
                    | Constant _ | Variable _ -> terms pending in
          terms [term] in
        inspect prefix right;
        let substitution = List.map2 (fun value variable -> value, to_variable variable) fixed prefix in
        let equation = instantiate_variables ~context:(Context.of_terms remaining) substitution equation |> Logic.generalise_list remaining in
        inspect fixed (right_side (conclusion (Logic.specialise_all equation)));
        if not (World.leq (grade equation) catalog.bound) then
          refuse "specialised pattern equation exceeds the selected world";
        equation) clauses in
    let entry = chosen (Equation_bundle.entry catalog.signature ~constant:call ~equations ~origin:source.origin) in
    Ok {call; source; dictionaries; entry; view; callbacks}
  with Refused problems -> Error problems
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.Specialisation message]

(* A helper with no executable equations of its own, such as the minimum of
   a linear order, may be presented at a closed dictionary by a checked fact
   of its declaring theory stated at a stronger class: [∀d x̄. f (σ d) x̄ = r],
   where [σ d] reduces to the actual dictionary once [d] is the stronger
   class's registered instance at the same carrier. The fact is instantiated
   at that instance and its dictionary arguments rewritten by the instances'
   canonical computation equations, giving [∀x̄. f D x̄ = r]. *)
let specialise_presented catalog call =
  Search_control.observe catalog.control @@ fun () ->
  let refuse message = raise (Refused [Problem.make Problem.SpecialisationPresentation message]) in
  let chosen = function Ok value -> value | Error problems -> raise (Refused problems) in
  try
    let helper, fixed = strip_applications call in
    let[@warning "-4"] name = match helper with Constant (symbol, _) -> symbol | _ -> refuse "presentation requires a constant helper" in
    let declaring = match Source_selection.declaring catalog.selection helper with
      | Source_selection.Theory context -> context
      | Foundation | Unretained -> refuse "presentation requires a retained declaring theory" in
    let classes = Type_class.dictionaries (Environment.create (Theory.environment declaring))
        (Ident.of_string name.name) in
    if classes = [] || List.length fixed <> List.length classes then
      refuse "presentation requires exactly the declared dictionary prefix";
    if not (List.for_all (fun value -> Signature.admits_term catalog.signature value
        && List.is_empty (free_variables value) && World.leq (term_support value) catalog.bound) fixed) then
      refuse "presentation dictionaries must be closed in the selected signature and world";
    let dictionaries = List.map (fun value -> chosen (Source_dictionary.admit catalog.dictionaries value)) fixed in
    let attempt ((fact : Theory.fact), original) =
      Search_control.step catalog.control;
      let theorem = Rewrite.types_apart_from [call] original in
      let rec body term = if is_forall term then body (snd (destruct_forall term)) else term in
      let proposition = body (conclusion theorem) in
      if not (is_equation proposition) then None else
      let head, arguments = strip_applications (left_side proposition) in
      (* Only this constant applied to enough arguments counts. *)
      match[@warning "-4"] head with
      | Constant (candidate, _) when symbol_equal candidate name && List.length arguments > List.length fixed -> (
          match type_match_opt (type_of head) (type_of helper) [] with
          | None -> None
          | Some substitution ->
          let theorem = instantiate_type_variables substitution theorem in
          let quantified, equation = Logic.specialise_all_variables [call] theorem in
          let left, _ = destruct_equation (conclusion equation) in
          let _, arguments = strip_applications left in
          let prefix = List.filteri (fun index _ -> index < List.length fixed) arguments
          and remaining = List.filteri (fun index _ -> index >= List.length fixed) arguments in
          let dictionary_variables = List.sort_uniq term_compare (List.concat_map free_variables prefix) in
          (* Every dictionary variable is a registered instance at its closed
             carrier; every other argument a distinct quantified variable. *)
          let instances = List.map (fun variable ->
              match Source_dictionary.ground_instances catalog.dictionaries (type_of variable) with
              | [instance] -> Some (instance, variable)
              | _ -> None) dictionary_variables in
          if List.exists Option.is_none instances
             || not (List.for_all is_variable remaining)
             || List.length (List.sort_uniq term_compare remaining) <> List.length remaining
             || List.exists (fun variable -> List.exists (term_equal variable) dictionary_variables) remaining
             || List.length quantified <> List.length remaining + List.length dictionary_variables
             || not (List.for_all (fun variable -> List.exists (term_equal variable) (remaining @ dictionary_variables))
                       quantified)
          then None else
          let substitution = List.map (fun found -> let instance, variable = Option.get found in
              instance, to_variable variable) instances in
          let equation = instantiate_variables ~context:(Context.of_terms remaining) substitution equation in
          let reduce = Conversion.try_conversion (Source_dictionary.computation_conversion catalog.dictionaries) in
          (* Rewrite exactly the dictionary prefix of [f p₁ … pₖ x̄]. *)
          let count = List.length arguments in
          let rec spine count =
            if count = 0 then Conversion.all_conversion else
            Conversion.then_conversion (Conversion.operator_conversion (spine (count - 1)))
              (if count <= List.length fixed then Conversion.operand_conversion reduce else Conversion.all_conversion) in
          let equation = Conversion.conversion_rule
              (Conversion.left_operand_conversion (spine count)) equation in
          let left, right = destruct_equation (conclusion equation) in
          let rec mentions = function
            | [] -> false
            | term :: pending -> match term with
              | Constant (symbol, _) when symbol_equal symbol name -> true
              | Application (f, x, _) -> mentions (f :: x :: pending)
              | Abstraction (_, body, _) -> mentions (body :: pending)
              | _ -> mentions pending in
          if not (term_equal left (make_applications (call, remaining))) || mentions [right]
             || not (World.leq (grade equation) catalog.bound) then None else
          let equation = Logic.generalise_list remaining equation in
          Some (fact, original, equation))
      | _ -> None
      | exception (Kernel.Refused _ | Refusal.Refused _) -> None in
    match List.find_map attempt (Source_selection.presentation catalog.selection helper) with
    | None -> refuse "no checked fact presents the helper at a registered instance"
    | Some (fact, original, equation) ->
        let source = chosen (Source_selection.presented catalog.selection helper fact original) in
        let entry = chosen (Equation_bundle.entry catalog.signature ~constant:helper ~equations:[equation]
            ~origin:source.origin) in
        Ok {call; source; dictionaries; entry; view = None; callbacks = []}
  with Refused problems -> Error problems
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.SpecialisationPresentation message]

(* A constant presented by instance code equations at exactly the closed
   dictionaries of the call, [∀x̄. f D p̄ = r], takes them as its source
   there, ahead of every other presentation. Their prefix is the call's
   own, so they are taken as they are: each clause matches variables and
   constructor patterns quantified over exactly their variables, and a
   recursive call keeps the dictionaries and is saturated. *)
let specialise_instance_code catalog call =
  Search_control.observe catalog.control @@ fun () ->
  let refuse message = raise (Refused [Problem.make Problem.Specialisation message]) in
  let chosen = function Ok value -> value | Error problems -> raise (Refused problems) in
  try
    let visit () = Search_control.step catalog.control in
    let helper, fixed = strip_applications call in
    let[@warning "-4"] symbol = match helper with Constant (symbol, _) -> symbol | _ -> refuse "instance code requires a constant" in
    let source = chosen (Source_selection.instance_coded catalog.selection call) in
    let classes = Type_class.dictionaries (Environment.create (Theory.environment catalog.theory))
        (Ident.of_string symbol.name) in
    if classes = [] || List.length fixed <> List.length classes then
      refuse "instance code requires exactly the declared dictionary prefix";
    if not (List.for_all (fun value -> Signature.admits_term catalog.signature value
        && List.is_empty (free_variables value) && World.leq (term_support value) catalog.bound) fixed) then
      refuse "instance code dictionaries must be closed in the selected signature and world";
    let dictionaries = List.map (fun value -> chosen (Source_dictionary.admit catalog.dictionaries value)) fixed in
    let rec clauses found = function
      | [] -> List.rev found
      | (groups, theorem) :: pending ->
          visit ();
          let proposition = conclusion theorem in
          if is_forall proposition then
            let variables, theorem = Logic.specialise_all_variables [call] theorem in
            clauses found ((groups @ [variables], theorem) :: pending)
          else if is_conjunction proposition then
            clauses found ((groups, Logic.left_conjunct theorem) :: (groups, Logic.right_conjunct theorem) :: pending)
          else if is_equation proposition then
            clauses ((List.concat groups, theorem) :: found) pending
          else refuse "expected unconditional instance code equations" in
    let equations = List.map (fun (variables, equation) ->
        let left, right = destruct_equation (conclusion equation) in
        let head, arguments = strip_applications left in
        let prefix = List.filteri (fun index _ -> index < List.length fixed) arguments
        and patterns = List.filteri (fun index _ -> index >= List.length fixed) arguments in
        if not (term_equal head helper && List.length prefix = List.length fixed && List.for_all2 term_equal prefix fixed) then
          refuse "instance code equation has a different instance";
        let pattern_variables = List.concat_map free_variables patterns |> List.sort_uniq term_compare in
        if List.length variables <> List.length pattern_variables ||
           not (List.for_all (fun variable -> List.exists (term_equal variable) pattern_variables) variables) then
          refuse "instance code equation has extra quantified variables";
        let rec mentions_self = function
          | [] -> false
          | term :: pending ->
              visit ();
              match term with
              | Constant (candidate, _) -> symbol_equal candidate symbol || mentions_self pending
              | Application (f, x, _) -> mentions_self (f :: x :: pending)
              | Abstraction (_, body, _) -> mentions_self (body :: pending)
              | Variable _ -> mentions_self pending in
        let rec terms = function
          | [] -> ()
          | term :: pending ->
              visit ();
              (* Only a beta-redex mentioning the helper is refused. *)
              (match[@warning "-4"] term with
               | Application (Abstraction _, _, _) when mentions_self [term] ->
                   refuse "recursive calls inside beta redexes require strict evaluation evidence"
               | _ -> ());
              let head, operands = strip_applications term in
              (* Only this constant is the helper. *)
              match[@warning "-4"] head with
              | Constant (candidate, _) when symbol_equal candidate symbol ->
                  if not (List.length operands = List.length arguments &&
                          List.for_all2 term_equal fixed (List.filteri (fun index _ -> index < List.length fixed) operands)) then
                    refuse "recursive call changes the instance or is unsaturated";
                  terms (operands @ pending)
              | _ -> match term with
                  | Application (f, x, _) -> terms (f :: x :: pending)
                  | Abstraction (_, body, _) -> terms (body :: pending)
                  | Constant _ | Variable _ -> terms pending in
        terms [right];
        Logic.generalise_list variables equation) (List.concat_map (fun theorem -> clauses [] [[], theorem]) source.equations) in
    let entry = chosen (Equation_bundle.entry catalog.signature ~constant:call ~equations ~origin:source.origin) in
    Ok {call; source; dictionaries; entry; view = None; callbacks = []}
  with Refused problems -> Error problems
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.Specialisation message]

let specialise catalog call =
  if Option.is_some (Source_selection.instance_code catalog.selection call) then specialise_instance_code catalog call else
  match specialise_call catalog ~view:None call with
  | Ok receipt -> Ok receipt
  | Error original ->
      (match specialise_patterns catalog ~view:None call with
       | Ok receipt -> Ok receipt
       | Error _ -> (match specialise_presented catalog call with Ok receipt -> Ok receipt | Error _ -> Error original))

let specialise_view catalog written =
  Search_control.observe catalog.control @@ fun () ->
  try
    let aliases = (Theory.syntax catalog.theory).aliases in
    let name = Namespace.resolve (Theory.scope catalog.theory)
        ~exists:(fun name -> Term_alias.mem name aliases) (Ident.of_string written) in
    match name with
    | None -> Error [Problem.make Problem.SpecialisationView ("unknown definition view " ^ written)]
    | Some name ->
        let canonical = Ident.to_string name in
        (match Term_alias.find canonical aliases with
         | None -> Error [Problem.make Problem.SpecialisationView ("unknown definition view " ^ written)]
         | Some call ->
             (match specialise_call catalog ~view:(Some canonical) call with
              | Ok receipt -> Ok receipt
              | Error original ->
                  (match specialise_patterns catalog ~view:(Some canonical) call with
                   | Ok receipt -> Ok receipt | Error _ -> Error original)))
  with Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.SpecialisationView message]
let validate catalog receipt =
  Search_control.observe catalog.control @@ fun () ->
  let rec dictionaries = function
    | [] -> Ok ()
    | first :: rest -> Result.bind (Source_dictionary.validate catalog.dictionaries first) (fun () -> dictionaries rest) in
  let rec callbacks = function
    | [] -> Ok ()
    | first :: rest -> Result.bind (Source_selection.validate catalog.selection first) (fun () -> callbacks rest) in
  Result.bind (callbacks receipt.callbacks) (fun () ->
  Result.bind (dictionaries receipt.dictionaries) (fun () ->
  Result.bind (Source_selection.validate catalog.selection receipt.source) (fun () ->
    let renewed = match receipt.view with
      | None -> specialise catalog receipt.call
      | Some name -> specialise_view catalog name in
    Result.bind renewed (fun current ->
      if not (term_equal receipt.call current.call) then
        Error [Problem.make Problem.SpecialisationReceipt "definition view no longer selects the same source call"]
      else if List.equal (fun first last -> alpha_equal (conclusion first) (conclusion last)
          && Signature.admits catalog.signature first && hypotheses first = [] && context first = []
          && World.leq (grade first) catalog.bound) receipt.entry.equations current.entry.equations
         && List.equal (fun first last -> term_equal (Source_dictionary.value first) (Source_dictionary.value last))
             receipt.dictionaries current.dictionaries
         && List.equal (fun first last -> term_equal first.Source_selection.constant last.Source_selection.constant)
             receipt.callbacks current.callbacks then Ok ()
      else Error [Problem.make ?primary:receipt.source.origin.source Problem.SpecialisationReceipt
          "specialisation no longer binds the current selected helper equation"]))))
