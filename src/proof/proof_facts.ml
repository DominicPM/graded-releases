[@@@warning "+4"]

(** Fact expressions evaluated to checked theorems, shared by structured
    commands and method arguments. *)

exception Rejected of Diagnostic.t

let ordinal n =
  let suffix = match n mod 100 with
    | 11 | 12 | 13 -> "th"
    | _ -> match n mod 10 with 1 -> "st" | 2 -> "nd" | 3 -> "rd" | _ -> "th" in
  string_of_int n ^ suffix

let type_variables_of_terms terms =
  List.concat_map Kernel.term_type_variables terms |> List.sort_uniq Kernel.type_compare

(* A theorem's type variables are rigid where its hypotheses, its context or
   the free variables of its conclusion use them: instantiating one there
   would change what the theorem depends on or which variable it speaks of. *)
let rigid_types theorem =
  type_variables_of_terms (Kernel.hypotheses theorem @ Kernel.context theorem @ Kernel.free_variables (Kernel.conclusion theorem))

(* A type variable renamed apart takes the first Greek letter free, as the
   source would name it, so that the instantiated fact is displayed as it
   could be written; only past the Greek letters is a name primed. *)
let fresh_type avoid ty =
  let free name = not (List.mem (Kernel.make_type_variable name) avoid) in
  match List.find_opt free Notation.greek with
  | Some name -> Kernel.make_type_variable name
  | None ->
      let rec go name = if free name then Kernel.make_type_variable name else go (name ^ "'") in
      go (Syntax.destruct_type_variable ty)

(* Instantiate [targets] by [values] simultaneously: unify each target's type
   with its value's, then substitute. The theorem's own flexible type
   variables are renamed apart from the values' first, so a type variable of
   the same name in a value is a different one. [names] are the targets'
   names as the fact quantifies them, before they were named apart from the
   proof's variables, for reporting. *)
let instantiate ~fixed ~describe ~names ?original theorem targets values =
  let local = rigid_types (Option.value ~default:theorem original) in
  let rigid = local @ List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) fixed in
  let own = List.filter (fun ty -> not (Syntax.type_member ty local))
      (type_variables_of_terms (Kernel.conclusion theorem :: targets)) in
  let avoid = ref (rigid @ type_variables_of_terms values @ own) in
  let renaming = List.map (fun ty -> let fresh = fresh_type !avoid ty in avoid := fresh :: !avoid; fresh, Kernel.to_type_variable ty) own in
  let theorem = Kernel.instantiate_type_variables renaming theorem and targets = List.map (Kernel.instantiate renaming) targets in
  let flexible = List.map fst renaming
    @ List.filter (fun ty -> not (Syntax.type_member ty rigid)) (type_variables_of_terms values) in
  let substitution = List.fold_left (fun substitution (index, ((name, target), value)) ->
      try Syntax.type_unify flexible substitution [Kernel.type_of target, Kernel.type_of value]
      with Syntax.Type_clash (left, _) ->
        let rigid_variable ty = Kernel.is_type_variable ty && Syntax.type_member ty rigid in
        let original ty = match List.find_opt (fun (fresh, _) -> fresh = ty) renaming with
          | Some (_, ty) -> (ty : Kernel.type_variable :> Kernel.simple_type) | None -> ty in
        (* The clash is met on the parameter's side first: a rigid type there
           is one the instantiation may not change, while a term whose own
           type is rigid simply has a type the parameter cannot take. Both
           name the parameter, so that terms supplied in the wrong order
           are seen to be. *)
        if rigid_variable (original left) then
          let rigid = Syntax.destruct_type_variable (original left) in
          Refusal.refuse (Printf.sprintf "%s would instantiate the rigid type %s of parameter %s; this proof's variables or the fact's assumptions depend on %s"
                      (describe index name) rigid name rigid)
        else
          Refusal.refuse (Printf.sprintf "%s has a type that parameter %s cannot take" (describe index name) name))
      [] (List.mapi (fun index pair -> index, pair) (List.combine (List.combine names targets) values)) in
  let apply term = Kernel.instantiate substitution (Kernel.instantiate renaming term) in
  apply, Kernel.instantiate_type_variables substitution theorem, List.map (Kernel.instantiate substitution) values

(* Only universally quantified dictionaries are resolved. Rigid dictionaries
   from a local theorem's context remain part of that theorem's assumptions. *)
let generalise ?syntax ~fixed variables theorem =
  let variables, theorem = List.fold_left (fun (variables, theorem) variable ->
      match syntax with
      | Some syntax when Option.is_some (Dictionary.class_of syntax (Kernel.type_of variable)) ->
          (match Dictionary.resolve syntax ~scope:(List.map Syntax.destruct_variable fixed) (Kernel.type_of variable) with
           | Ok value -> variables, Conversion.instantiate_theorem [value, Kernel.to_variable variable] theorem
           | Error _ -> variable :: variables, theorem)
      | _ -> variable :: variables, theorem) ([], theorem) variables in
  Logic.generalise_list (List.rev variables) theorem

let resolve_dictionaries ~syntax ~fixed ~dictionaries theorem =
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion theorem) in
  if not (List.exists (fun v -> Option.is_some (Dictionary.class_of syntax (Kernel.type_of v))) quantified) then theorem
  else
    let variables, body = Logic.specialise_all_variables fixed theorem in
    let resolved = generalise ~syntax ~fixed variables body in
    if Kernel.alpha_equal (Kernel.conclusion resolved) (Kernel.conclusion theorem) then theorem
    else Conversion.conversion_rule (Dictionary_matching.canonical_dictionaries_conversion dictionaries) resolved

let name_of variable = fst (Syntax.destruct_variable variable)

(* [written] names a parameter as its fact was written, for reporting. *)
let specialise_written ?syntax ?(fixed = []) ~written terms theorem =
  let parameters, _ = Syntax.strip_forall (Kernel.conclusion theorem) in
  let dictionary variable = match syntax with
    | None -> false
    | Some syntax -> Option.is_some (Dictionary.class_of syntax (Kernel.type_of variable)) in
  let explicit = List.filter (fun variable -> not (dictionary variable)) parameters in
  if List.length terms > List.length explicit then
    Refusal.refuse (Printf.sprintf "%d terms were supplied, but the fact has %d universal parameters"
                (List.length terms) (List.length explicit));
  (* The parameters named apart from the proof's variables, each paired with
     the parameter as the fact quantifies it. *)
  let variables, body = Logic.specialise_all_variables fixed theorem in
  let explicit = List.filter (fun (variable, _) -> not (dictionary variable)) (List.combine variables parameters) in
  let selected, parameters = List.split (List.filteri (fun i _ -> i < List.length terms) explicit) in
  let names = List.map written parameters in
  let describe index _ = Printf.sprintf "the %s term" (ordinal (index + 1)) in
  let apply, body, terms = instantiate ~fixed ~describe ~names ~original:theorem body selected terms in
  let body = Conversion.instantiate_theorem (List.combine terms (List.map (fun v -> Kernel.to_variable (apply v)) selected)) body in
  let remaining = List.filter (fun variable -> not (Syntax.term_member variable selected)) variables |> List.map apply in
  generalise ?syntax ~fixed remaining body |> Conversion.beta_rule

let specialise ?syntax ?fixed terms theorem = specialise_written ?syntax ?fixed ~written:name_of terms theorem

(* The terms supplied for [targets], elaborated jointly: a term whose
   parameter's type is known, once the fact's own type variables are
   instantiated by the terms already elaborated, is elaborated at that type,
   so that [trichotomy[of b 0]] reads [0] at [b]'s type. While no parameter's
   type is known, the first term that elaborates on its own is taken. A term
   is elaborated once per type it is expected at. *)
let elaborate_jointly ~fixed ~elaboration_failure ~elaborate theorem targets =
  let local = rigid_types theorem in
  let rigid = local @ List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) fixed in
  let is_rigid ty = Syntax.type_member ty rigid in
  (* The fact's own type variables are renamed apart first, as the
     instantiation renames them, so that one sharing its name with a type
     the proof fixes is not taken for that type. *)
  let own = List.filter (fun ty -> not (Syntax.type_member ty local)) (type_variables_of_terms (Kernel.conclusion theorem :: targets)) in
  let avoid = ref (rigid @ own) in
  let renaming = List.map (fun ty -> let fresh = fresh_type !avoid ty in avoid := fresh :: !avoid; fresh, Kernel.to_type_variable ty) own in
  let targets = List.map (Kernel.instantiate renaming) targets in
  let flexible = ref (List.map fst renaming) in
  let substitution = ref [] in
  let absorb target value =
    let own = List.filter (fun ty -> not (is_rigid ty)) (Kernel.term_type_variables value) in
    let renaming = List.map (fun ty -> let fresh = fresh_type !avoid ty in avoid := fresh :: !avoid; fresh, Kernel.to_type_variable ty) own in
    flexible := List.map fst renaming @ !flexible;
    (* A clash is reported by the instantiation itself, which names it. *)
    try substitution := Syntax.type_unify !flexible !substitution
          [Kernel.type_of target, Kernel.substitute_types renaming (Kernel.type_of value)]
    with Syntax.Type_clash _ -> () in
  let results = Array.make (List.length targets) None in
  let targets = Array.of_list targets in
  let pending () = List.filter (fun i -> Option.is_none results.(i)) (List.init (Array.length targets) Fun.id) in
  let known i =
    let ty = Kernel.substitute_types !substitution (Kernel.type_of targets.(i)) in
    if List.for_all is_rigid (Kernel.type_variables ty) then Some ty else None in
  let refusal e =
    not (Control_exception.is_control e)
    && (match e with Internal_error.Violated _ -> false | _ -> elaboration_failure e) in
  (* A term that does not elaborate at its parameter's type is read on its
     own, so that the instantiation reports the mismatch in its terms. *)
  let take i expected =
    let value = match expected with
      | None -> elaborate i None
      | Some _ ->
          try elaborate i expected with
          | e when refusal e -> (try elaborate i None with e' when refusal e' -> raise e) in
    results.(i) <- Some value;
    absorb targets.(i) value in
  let rec loop () =
    match pending () with
    | [] -> ()
    | waiting ->
        (match List.filter_map (fun i -> Option.map (fun ty -> i, ty) (known i)) waiting with
         | (i, ty) :: _ -> take i (Some ty)
         | [] ->
             let rec first failure = function
               | [] -> (match failure with Some e -> raise e | None -> ())
               | i :: rest ->
                   (match take i None with
                    | () -> ()
                    | exception e when refusal e -> first (if Option.is_none failure then Some e else failure) rest) in
             first None waiting);
        loop () in
  loop ();
  Array.to_list (Array.map (function Some result -> result | None -> Internal_error.violated "a fact was left unresolved") results)

(* The elaborator of the terms supplied as a transformation's arguments, at
   the type expected of each, remembered per term and type. *)
let memoised term ranges =
  let table = Hashtbl.create 8 in
  let ranges = Array.of_list ranges in
  fun i expected ->
    match Hashtbl.find_opt table (i, expected) with
    | Some value -> value
    | None -> let value = term ?expected ranges.(i) in Hashtbl.add table (i, expected) value; value

(* [specialise] with its terms elaborated at the types of the parameters
   they instantiate. *)
let specialise_elaborating ?syntax ?(fixed = []) ~written ~elaboration_failure ~count ~elaborate theorem =
  let variables, _ = Syntax.strip_forall (Kernel.conclusion theorem) in
  let dictionary variable = match syntax with
    | None -> false
    | Some syntax -> Option.is_some (Dictionary.class_of syntax (Kernel.type_of variable)) in
  let explicit = List.filter (fun variable -> not (dictionary variable)) variables in
  let targets = List.filteri (fun i _ -> i < count) explicit in
  let terms =
    if List.length targets < count then List.init count (fun i -> elaborate i None)
    else elaborate_jointly ~fixed ~elaboration_failure ~elaborate theorem targets in
  specialise_written ?syntax ~fixed ~written terms theorem

let premise_of theorem =
  let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
  try Some (fst (Syntax.destruct_implication body)) with Refusal.Refused _ -> None

(* [∀xs. a ∧ b ⇒ c] as [∀xs. a ⇒ b ⇒ c]: a conjunctive premise, such as the
   bundled cases of an induction rule, met one conjunct at a time. *)
let split_conjunctive_premise theorem =
  let variables, body = Logic.specialise_all_variables [] theorem in
  let premise, _ = Syntax.destruct_implication (Kernel.conclusion body) in
  let left, right = Syntax.destruct_conjunction premise in
  let result = Logic.modus_ponens body (Logic.conj (Conversion.assumption left) (Conversion.assumption right)) in
  Logic.generalise_list variables (Logic.discharge left (Logic.discharge right result))

(* Whether a proposition equates two dictionaries of one class, as the
   coherence premise of a sort and a class's coherence law do. *)
let dictionary_equation syntax proposition =
  match Syntax.as_equation proposition with
  | Some (left, _) -> Option.is_some (Dictionary.class_of syntax (Kernel.type_of left))
  | None -> false

let coherence_facts syntax variables facts =
  match Dictionary.coherence syntax variables with
  | [] -> []
  | coherence -> List.filter (fun th -> List.exists (Kernel.alpha_equal (Kernel.conclusion th)) coherence) facts

let discharge_coherence ~syntax ~fixed ~dictionaries theorem =
  match premise_of theorem with
  | Some premise when dictionary_equation syntax premise ->
      let variables, body = Logic.specialise_all_variables fixed (resolve_dictionaries ~syntax ~fixed ~dictionaries theorem) in
      let rec discharge th =
        match Syntax.as_implication (Kernel.conclusion th) with
        | Some (premise, _) when dictionary_equation syntax premise ->
            let left, right = Syntax.destruct_equation premise in
            (match Rewrite.dictionaries_equal dictionaries left right with
             | Some equation -> discharge (Logic.modus_ponens th equation)
             | None -> th)
        | _ -> th in
      let discharged = discharge body in
      if discharged == body then theorem else Logic.generalise_list variables discharged
  | _ -> theorem

(* The types a fact gives the type variables of a premise it was meant to
   meet: wherever the two have the same shape, each leaf's type is matched,
   and a leaf that does not match settles nothing. *)
let premise_types premise fact =
  let rec walk theta (premise : Kernel.term) (fact : Kernel.term) = match premise, fact with
    | Application (f, x, _), Application (g, y, _) -> walk (walk theta f g) x y
    | Abstraction (v, b, _), Abstraction (w, c, _) -> walk (walk theta (Kernel.var_term v) (Kernel.var_term w)) b c
    | (Variable _ | Constant _ | Application _ | Abstraction _), (Variable _ | Constant _ | Application _ | Abstraction _) ->
        (match Syntax.type_match_opt (Kernel.type_of premise) (Kernel.type_of fact) theta with Some shape -> shape | None -> theta) in
  walk [] premise fact

(* Why the class instance [type_class] at the closed type [carrier] does not
   resolve here, if it does not. A dictionary meets a fact's only along routes
   through the instances of its superclasses, so each of those must resolve
   as well; one that a theory of the ancestry declares but no import makes
   visible is [Hidden], named with that theory. *)
type absence = Hidden of string | Unresolved of string

let absence ?(scope = Namespace.empty) syntax (type_class, carrier) =
  let classes = syntax.Syntax_context.classes in
  let shown carrier = Printer.string_of_type_in (Printer.options syntax) scope carrier in
  let needs = Printf.sprintf "the theorem needs %s %s" (Ident.basename type_class) (shown carrier) in
  List.find_map (fun ancestor ->
      match Class_registry.find classes ancestor with
      | None -> None
      | Some entry ->
          let target = Kernel.substitute_types [carrier, Kernel.to_type_variable entry.parameter] entry.ty in
          match Dictionary.resolve syntax ~scope:[] target with
          | Ok _ -> None
          | Error reason ->
              match Class_registry.find_at classes ~type_class:ancestor carrier,
                    Class_registry.hidden_at classes ~type_class:ancestor carrier with
              | None, Some hidden ->
                  let owner = match List.rev (Ident.components hidden.name) with
                    | _ :: (_ :: _ as path) -> String.concat "." (List.rev path)
                    | _ -> Ident.to_string hidden.name in
                  if ancestor = type_class then
                    Some (Hidden (Printf.sprintf "%s, whose instance is declared in %s, which is not imported here: import it"
                                    needs owner))
                  else
                    Some (Hidden (Printf.sprintf "%s, and the instance %s %s it rests on is declared in %s, which is not imported here: import it"
                                    needs (Ident.basename ancestor) (shown carrier) owner))
              | _ -> Some (Unresolved (needs ^ ", and " ^ reason)))
    (type_class :: Class_registry.superclass_closure classes [type_class])

(* The class and closed carrier of a dictionary variable's type, if it is one. *)
let closed_dictionary syntax ty =
  match Dictionary.class_of syntax ty, ty with
  | Some type_class, Kernel.Type_application (_, [carrier], _) when Kernel.type_variables carrier = [] ->
      Some (type_class, carrier)
  | (Some _ | None), (Kernel.Type_variable _ | Kernel.Type_application _) -> None

let missing_instance ?scope syntax theorem part target =
  let theta = premise_types part target in
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion theorem) in
  let variables = quantified @ Kernel.free_variables (Kernel.conclusion theorem) @ Kernel.context theorem in
  let required = List.filter_map (fun variable ->
      closed_dictionary syntax (Kernel.substitute_types theta (Kernel.type_of variable))) variables in
  let clause = function Hidden message | Unresolved message -> ": " ^ message in
  Option.value ~default:"" (List.find_map (fun needed -> Option.map clause (absence ?scope syntax needed)) required)

(* An instantiation that fixes a dictionary at a closed type whose instance
   the ancestry declares but no import makes visible is refused there,
   naming the theory to import. Left quantified, the dictionary would reach
   a method as an inhabitance obligation, [∃d. ⊤], that no proof should
   have to discharge and that search can only founder on. *)
let refuse_hidden_dictionaries ?scope syntax theorem =
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion theorem) in
  List.iter (fun variable ->
      match Option.bind (closed_dictionary syntax (Kernel.type_of variable)) (absence ?scope syntax) with
      | Some (Hidden message) -> Refusal.refuse message
      | Some (Unresolved _) | None -> ()) quantified;
  theorem

(* [lifted ~avoid meet fact]: a supplied fact with premises of its own,
   [∀xs. A ⇒ B], meets a rule's premise by its conclusion [B], as Isabelle's
   [OF] composes, and its premises become the first of the result. The
   fewest of them are set aside that let [meet] use what remains; the
   fact's variables left in the result are quantified again. *)
let lifted ~avoid meet fact =
  let variables, opened = Logic.specialise_all_variables avoid fact in
  let rec peel taken th =
    match Syntax.as_implication (Kernel.conclusion th) with
    | None -> None
    | Some (antecedent, _) ->
        let th = Logic.undischarge th and taken = antecedent :: taken in
        match meet th with
        | result ->
            let result = List.fold_left (fun result antecedent -> Logic.discharge antecedent result) result taken in
            let assumed = Kernel.free_variables_of_list (Kernel.hypotheses result) in
            let free = Kernel.free_variables (Kernel.conclusion result) in
            let open_again v = List.exists (Kernel.alpha_equal v) free && not (List.exists (Kernel.alpha_equal v) assumed) in
            Some (Logic.generalise_list (List.filter open_again variables) result)
        | exception Refusal.Refused _ -> peel taken th in
  peel [] opened

let evaluate_values ?syntax ?scope ?(elaboration_failure = function Refusal.Refused _ -> true | _ -> false) ?(calculation = Calculation_rules.empty) ?(fixed = []) ?(coherence = []) ?(stated = fun _ -> None) ?(unknown = fun name -> "unknown fact " ^ Ident.to_string name) ?(mismatch = fun ~premise:_ _ -> None) ~control ~resolve ~(term : ?expected:Kernel.simple_type -> Source.range -> Kernel.term) ~simplifier expressions =
  (* The dictionaries with the context's coherence premises among their
     equations: a supplied fact meets a premise through them as a chained
     fact meets a rule's, two routes to one ancestor from the context's
     dictionaries agreeing by the premise that says so. *)
  let cohering = lazy (match coherence with
    | [] -> Simp.dictionaries simplifier
    | facts -> Dictionary_matching.add_equations (Simp.dictionaries simplifier) facts) in
  (* A fact stated over a sort may carry its coherence premises, which the
     context's, and the classes' coherence laws, discharge where the fact
     meets a premise only without them. *)
  let cohered = match syntax with
    | None -> Fun.id
    | Some syntax ->
        fun th -> match premise_of th with
          | Some premise when dictionary_equation syntax premise ->
              discharge_coherence ~syntax ~fixed ~dictionaries:(Lazy.force cohering) th
          | Some _ | None -> th in
  let reject range message =
    raise (Rejected (Diagnostic.error ~code:Diagnostic.Proof_fact_transformation ~phase:Diagnostic.Elaboration range message)) in
  (* Instantiation resolves a fact's dictionaries at the types of the terms
     supplied, along whichever route resolution takes; the result is put in
     canonical form, as the elaborator's own terms are, so that it meets
     them syntactically. *)
  let canonical th = Conversion.conversion_rule (Dictionary_matching.canonical_dictionaries_conversion (Lazy.force cohering)) th in
  let refuse_hidden theorem = match syntax with
    | Some syntax -> refuse_hidden_dictionaries ?scope syntax theorem
    | None -> theorem in
  let rec facts expressions = List.concat_map expression expressions
  and expression (reference : Fact_expression.t) =
    Search_control.step control;
    let values = match reference.literal with
      | Some statement ->
          (match stated (term statement) with
           | Some value -> [value]
           | None -> raise (Rejected (Diagnostic.error ~code:Diagnostic.Fact_unknown ~phase:Diagnostic.Elaboration reference.range
                                        "no fact in scope states this proposition")))
      | None ->
          (match resolve reference with
           | Some values -> values
           | None -> raise (Rejected (Diagnostic.error ~code:Diagnostic.Fact_unknown ~phase:Diagnostic.Elaboration reference.range
                                        (unknown reference.name)))) in
    let values = match reference.index with
      | None -> values
      | Some index -> (match List.nth_opt values (index - 1) with
          | Some th -> [th]
          | None -> Refusal.refuse (Printf.sprintf "fact %s has %d %s; member %d does not exist"
              (Ident.to_string reference.name) (List.length values)
              (if List.length values = 1 then "member" else "members") index)) in
    let locations = if List.length reference.locations = List.length reference.transformations
      then reference.locations else List.map (fun _ -> reference.range) reference.transformations in
    List.fold_left (fun values (transformation, range) ->
        Search_control.step control;
        let within name action = try action () with Refusal.Refused {reason = message; _} -> reject range (name ^ ": " ^ message) in
        match transformation with
        | Fact_expression.Case_names names -> within "case_names" (fun () -> List.map (Fact_value.name_cases names) values)
        | Symmetric -> within "symmetric" (fun () ->
            List.map (Fact_value.transform ~fixed ~cases:false (fun {subject; _} ->
                Calculation_rules.symmetric ~control calculation subject)) values)
        | With premises ->
            let premises = facts premises in
            within "OF" (fun () -> List.map (fun value ->
                snd (List.fold_left (fun (index, value) premise ->
                    (match premise_of value.Fact_value.theorem with
                     | None -> Refusal.refuse (Printf.sprintf "the fact has no premise left for the %s supplied fact" (ordinal index))
                     | Some _ -> ());
                    let dictionaries = Lazy.force cohering in
                    (* A fact matching the premise as it stands is supplied
                       as before, a class law whose dictionary none of the
                       premise's reaches being settled at the proof's own,
                       as a law of Archimedean rings meets the premise of
                       one of ordered fields over an Archimedean field;
                       failing that, the two are unified, as a
                       chained fact is with a rule's premise. A conjunctive
                       premise the fact meets neither way is met conjunct by
                       conjunct: the fact discharges its first conjunct, and
                       the next facts the rest. *)
                    index + 1, Fact_value.transform ~fixed ~others:[premise] (fun {subject; others; _} ->
                    let premise = match others with premise :: _ -> premise | [] -> Internal_error.violated "a conjunctive premise has no other part" in
                    let rec supplied premise th =
                      try Rewrite.match_mp ~control ~dictionaries ~scope:fixed th premise with Refusal.Refused _ as failure ->
                      try Rules.discharge_premise ~dictionaries ~fixed th premise with Refusal.Refused _ ->
                      match premise_of th with
                      | Some part when Syntax.is_conjunction part -> supplied premise (split_conjunctive_premise th)
                      | _ -> raise failure in
                    let supply premise th =
                      try supplied premise th with Refusal.Refused _ as failure ->
                        let th' = cohered th and premise' = cohered premise in
                        if th' == th && premise' == premise then raise failure else supplied premise' th' in
                    let avoid = fixed @ Kernel.context subject @ Kernel.free_variables (Kernel.conclusion subject)
                      @ Kernel.free_variables_of_list (Kernel.hypotheses subject) in
                    try supply premise subject with Refusal.Refused _ ->
                      match lifted ~avoid (fun premise -> supply premise subject) premise with
                      | Some result -> result
                      | None ->
                      let explanation = match premise_of subject with
                        | None -> ""
                        | Some part ->
                            match (match syntax with
                                | Some syntax -> missing_instance ?scope syntax subject part (Kernel.conclusion premise)
                                | None -> "") with
                            | "" -> Option.value ~default:"" (mismatch ~premise:part (Kernel.conclusion premise))
                            | missing -> missing in
                      Refusal.refuse (Printf.sprintf "the %s supplied fact does not match the fact's next premise%s" (ordinal index)
                                  explanation)) value) (1, value) premises)) values)
        | Of ranges ->
            let elaborate = memoised term ranges in
            within "of" (fun () -> List.map (Fact_value.transform ~fixed (fun {subject; written; _} ->
                refuse_hidden (canonical (specialise_elaborating ?syntax ~fixed ~written ~elaboration_failure ~count:(List.length ranges) ~elaborate subject)))) values)
        | Where bindings ->
            (* A binding named by a type variable instantiates the fact's type
               variable of that name with the type written, and the
               dictionaries its classes then take resolve there, as they do
               when a term fixes the type. *)
            let types, bindings = List.partition (fun (name, _) -> Lexer.type_variable name) bindings in
            let elaborate = memoised term (List.map snd bindings) in
            within "where" (fun () ->
            if List.length bindings <> List.length (List.sort_uniq (fun (a, _) (b, _) -> String.compare a b) bindings)
               || List.length types <> List.length (List.sort_uniq (fun (a, _) (b, _) -> String.compare a b) types) then
              Refusal.refuse "a universal parameter is instantiated twice";
            let typed th = if types = [] then th else
              let syntax = match syntax with
                | Some syntax -> syntax
                | None -> Refusal.refuse "a type variable cannot be instantiated here" in
              let present = Kernel.term_type_variables (Kernel.conclusion th) in
              let substitution = List.map (fun (name, range) ->
                  let variable = Kernel.make_type_variable name in
                  if not (List.exists (Kernel.type_equal variable) present) then
                    Refusal.refuse ("no type variable named " ^ name);
                  let ty = match Parser.parse_type_range syntax ?scope range with
                    | Ok ty -> ty
                    | Error diagnostic -> raise (Rejected diagnostic) in
                  ty, Kernel.to_type_variable variable) types in
              Kernel.instantiate_type_variables substitution th
              |> resolve_dictionaries ~syntax ~fixed ~dictionaries:(Simp.dictionaries simplifier)
              |> refuse_hidden_dictionaries ?scope syntax
              |> canonical in
            List.map (Fact_value.transform ~fixed (fun {subject; written; _} ->
                let th = typed subject in
                if bindings = [] then th else
                (* A parameter is addressed by the name its fact was written
                   with, whatever the transformations have named it. *)
                let original, _ = Syntax.strip_forall (Kernel.conclusion th) in
                let named = List.map (fun (name, _) ->
                    match List.filter (fun v -> written v = name) original with
                    | [] -> Refusal.refuse ("no universal parameter named " ^ name)
                    | [variable] -> variable
                    | _ -> Refusal.refuse ("more than one universal parameter is named " ^ name)) bindings in
                let values = elaborate_jointly ~fixed ~elaboration_failure ~elaborate th named in
                let bindings = List.combine (List.map fst bindings) values in
                let fresh, body = Logic.specialise_all_variables (Kernel.context th @ List.concat_map (fun (_, t) -> Kernel.free_variables t) bindings) th in
                let selected = List.map2 (fun variable (name, value) ->
                    match List.find_opt (fun (v, _) -> Kernel.term_equal v variable) (List.combine original fresh) with
                    | Some (_, variable) -> variable, value
                    | None -> Refusal.refuse ("no single universal parameter named " ^ name)) named bindings in
                let describe _ name = "the term for " ^ name in
                let targets = List.map fst selected in
                let apply, body, values = instantiate ~fixed ~describe ~names:(List.map fst bindings) ~original:th body targets (List.map snd selected) in
                let remaining = List.filter (fun v -> not (Syntax.term_member v targets)) fresh |> List.map apply in
                Conversion.instantiate_theorem (List.combine values (List.map (fun v -> Kernel.to_variable (apply v)) targets)) body |> generalise ?syntax ~fixed remaining |> Conversion.beta_rule
                |> canonical |> refuse_hidden)) values)
        | Simplified references ->
            let rewrites = Fact_value.theorems (facts references) in
            within "simplified" (fun () ->
                List.map (Fact_value.transform ~fixed ~cases:false (fun {subject; _} ->
                    Simp.simplify (Simp.with_control simplifier control) rewrites subject)) values))
      values (List.combine reference.transformations locations) in
  facts expressions

let evaluate ?syntax ?scope ?elaboration_failure ?calculation ?fixed ?coherence ?stated ?unknown ~control ~resolve ~term ~simplifier expressions =
  evaluate_values ?syntax ?scope ?elaboration_failure ?calculation ?fixed ?coherence ?unknown ?stated:(Option.map (fun stated p -> Option.map Fact_value.make (stated p)) stated) ~control ~resolve:(fun reference -> Option.map (List.map Fact_value.make) (resolve reference))
    ~term ~simplifier expressions |> Fact_value.theorems

let shorter_citation theory ~bound ~local ~written site (fact : Theory.fact) =
  let as_written = Source.slice site in
  if not (String.equal as_written (Ident.to_string written)) then None else
  let exists key = Option.is_some (Theory.find_fact theory (Ident.of_string key)) in
  let short = Ident.to_string (Namespace.shorten (Theory.scope theory) ~exists fact.name) in
  if String.length short >= String.length as_written || local short then None
  else
    let name = Ident.of_string short in
    match Theory.cite theory ~bound name, Theory.resolve_procedure theory name with
    | Some (cited, _), None when Ident.to_string cited.name = Ident.to_string fact.name -> Some short
    | (Some _ | None), _ -> None
    | exception Refusal.Refused _ -> None
