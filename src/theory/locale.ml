(** All logical work here is specialisation, discharge and modus ponens. *)
type t = { parameters : Kernel.term list; assumptions : (string * Kernel.term) list }

[@@@warning "+4"]

let parameters locale = locale.parameters
let assumptions locale = locale.assumptions

let equivalent_theorems left right =
  let same_terms xs ys = List.length xs = List.length ys && List.for_all2 Kernel.alpha_equal xs ys in
  left == right
  || (Kernel.alpha_equal (Kernel.conclusion left) (Kernel.conclusion right)
      && same_terms (Kernel.hypotheses left) (Kernel.hypotheses right)
      && List.equal Kernel.term_equal (Kernel.context left) (Kernel.context right)
      && World.leq (Kernel.grade left) (Kernel.grade right)
      && World.leq (Kernel.grade right) (Kernel.grade left))

let equivalent left right =
  List.equal Kernel.term_equal left.parameters right.parameters
  && List.length left.assumptions = List.length right.assumptions
  && List.for_all2 (fun (a, p) (b, q) -> a = b && Kernel.alpha_equal p q) left.assumptions right.assumptions

let make signature ~parameters ~assumptions =
  let names = List.map (fun v -> fst (Syntax.destruct_variable v)) parameters in
  if List.length names <> List.length (List.sort_uniq String.compare names) then
    Refusal.refuse "locale parameters must have distinct names";
  let labels = List.map fst assumptions in
  if List.length labels <> List.length (List.sort_uniq String.compare labels) then
    Refusal.refuse "locale assumptions must have distinct names";
  List.iter (fun term ->
      if not (Kernel.Signature.admits_term signature term) then
        Refusal.refuse "locale refers to a declaration outside its signature")
    (parameters @ List.map snd assumptions);
  List.iter (fun (_, p) ->
      if not (Kernel.type_equal (Kernel.type_of p) Kernel.prop_type) then Refusal.refuse "a locale assumption must be a proposition";
      if not (Kernel.free_variables_within parameters p) then Refusal.refuse "a locale assumption uses an unfixed variable") assumptions;
  (* Kept made of interned nodes ({!Kernel.share_term}), as a theory image
     reads it back and as a theory keeps its facts, so that the assumptions
     a context opens are physically those its imported facts carry as
     hypotheses whether the locale was checked from source or read from an
     image: comparing them costs the same either way. *)
  {parameters = List.map Kernel.share_term parameters;
   assumptions = List.map (fun (label, assumption) -> label, Kernel.share_term assumption) assumptions}

let opened locale theorem =
  try Logic.specialise_list locale.parameters theorem with Refusal.Refused _ ->
    Refusal.refuse "the theorem does not quantify over the locale's parameters"

let assume_all locale th =
  List.fold_left (fun th (_, premise) ->
      match Syntax.as_implication (Kernel.conclusion th) with
      | Some (expected, _) when Kernel.alpha_equal expected premise -> Logic.modus_ponens th (Kernel.assume ~context:(Kernel.Context.of_terms locale.parameters) premise)
      | _ -> Refusal.refuse "the theorem does not assume the locale's assumptions in order")
    th locale.assumptions

let localise locale theorem = assume_all locale (opened locale theorem)

let localise_opened = assume_all

let consequent locale theorem =
  List.fold_left (fun term _ -> snd (Syntax.destruct_implication term)) (Kernel.conclusion theorem) locale.assumptions

(* The same refusals as [localise], by the shape of the statement alone: a
   template of the locale quantifies over its parameters, then assumes its
   assumptions in order. Transporting a template infers its instance from
   the template itself, so nothing is gained by inferring this as well. *)
let check_template locale theorem =
  let rec binders variables term = function
    | [] -> List.rev variables, term
    | _ :: rest ->
        match Syntax.as_forall term with
        | Some (variable, body) -> binders (variable :: variables) body rest
        | None -> Refusal.refuse "the theorem does not quantify over the locale's parameters" in
  let variables, body = binders [] (Kernel.conclusion theorem) locale.parameters in
  if not (List.for_all2 (fun variable parameter -> Kernel.type_equal (Kernel.type_of variable) (Kernel.type_of parameter))
            variables locale.parameters) then
    Refusal.refuse "the theorem does not quantify over the locale's parameters";
  let substitution = List.map2 (fun variable parameter -> variable, Kernel.to_variable parameter) variables locale.parameters in
  ignore (List.fold_left (fun body (_, premise) ->
      match Syntax.as_implication body with
      | Some (expected, rest) when Kernel.alpha_equal expected (Kernel.substitute substitution premise) -> rest
      | _ -> Refusal.refuse "the theorem does not assume the locale's assumptions in order")
    body locale.assumptions)

let export locale theorem =
  Logic.generalise_list locale.parameters (List.fold_right (fun (_, p) th -> Logic.discharge p th) locale.assumptions theorem)

type instance = {
  locale : t;
  arguments : Kernel.term list;
  types : (Kernel.simple_type * Kernel.type_variable) list;
  obligation : Kernel.term;
  assumptions : (string * Kernel.term) list;
}

let show_type ty = Printer.string_of_type (Printer.options Logical_syntax.initial) ty

let show_term term = Printer.string_of_term (Printer.options Logical_syntax.initial) term

let instantiate ?name locale arguments =
  let described = match name with Some name -> "locale " ^ name | None -> "the locale" in
  let expected = List.length locale.parameters and given = List.length arguments in
  if given <> expected then
    Refusal.refuse (Printf.sprintf "%s takes %d argument%s, but %d %s given" described
      expected (if expected = 1 then "" else "s") given (if given = 1 then "was" else "were"));
  let types = List.fold_left2 (fun types parameter argument ->
      let name, ty = Syntax.destruct_variable parameter in
      match Syntax.type_match_opt ty (Kernel.type_of argument) types
      with Some shape -> shape | None ->
        match Syntax.type_match_opt ty (Kernel.type_of argument) [] with
        | Some _ -> Refusal.refuse ("the argument " ^ show_term argument ^ " : " ^ show_type (Kernel.type_of argument)
                         ^ " for parameter " ^ name ^ " of " ^ described ^ " instantiates the parameter types inconsistently with the earlier arguments")
        | None ->
            Refusal.refuse ("the argument " ^ show_term argument ^ " has type " ^ show_type (Kernel.type_of argument)
                      ^ ", but parameter " ^ name ^ " of " ^ described ^ " has type " ^ show_type ty))
      [] locale.parameters arguments in
  let substitution = List.map2 (fun argument parameter -> argument, Kernel.to_variable (Kernel.instantiate types parameter)) arguments locale.parameters in
  let assumptions = List.map (fun (label, p) -> label, Kernel.substitute substitution (Kernel.instantiate types p)) locale.assumptions in
  {locale; arguments; types; assumptions; obligation = Syntax.make_conjunctions (List.map snd assumptions)}

let obligation instance = instance.obligation
let arguments instance = instance.arguments
let support instance =
  List.fold_left (fun world argument -> World.join world (Kernel.term_support argument)) World.intuitionistic instance.arguments
let instance_assumptions instance = instance.assumptions

(* What transporting a template across an interpretation has in common
   from one template to the next, proved once for the interpretation. Over
   a proposition [hole] standing for the transported statement, with [chain]
   the instance's assumptions implying [hole]: [exporting] is
   [chain ⊢ a₁ ⇒ … ⇒ aₙ ⇒ hole] for the target's assumptions [aᵢ], and
   [localising] is [chain, a₁, …, aₙ ⊢ hole], both without hypotheses besides. *)
type bridge = {
  hole : Kernel.term;
  exporting : Kernel.thm;
  localising : Kernel.thm;
  shared : Kernel.simple_type list;
  (** The type variables of the locale's parameters and assumptions, which an instance leaves be. *)
  brought : Kernel.term list;
  (** What the instance brings that a template's own type variables must not meet. *)
  typed : bool;
  (** Whether there are type variables for them to meet, or types to instantiate. *)
  substitution : (Kernel.term * Kernel.var) list;
  (** The arguments for the parameters, as variables at the instance's types. *)
}

type interpretation = {
  instance : instance;
  premises : Kernel.thm list;
  bridge : bridge option;
  variables : Kernel.term list;
  assumed : Kernel.term list;
  (** The variable context and the assumptions of the goal it was certified
      in, from which the bridge was built. *)
}

let build_bridge instance premises ~variables ~assumed =
  try
    let hole = Kernel.make_variable ("\000bridge", Kernel.prop_type) in
    let context = Syntax.variable_set (hole :: variables) in
    let assumptions = assumed in
    let chain = List.fold_right (fun (_, premise) rest -> Syntax.make_implication (premise, rest)) instance.assumptions hole in
    let body = List.fold_left Logic.modus_ponens (Kernel.assume ~context:(Kernel.Context.of_terms context) chain) premises in
    let exporting = List.fold_right Logic.discharge assumptions body in
    let localising = List.fold_left (fun th assumption ->
        if List.exists (Kernel.alpha_equal assumption) (Kernel.hypotheses th) then th else Logic.add_assum assumption th)
        body assumptions in
    let only allowed th = List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) allowed) (Kernel.hypotheses th) in
    let shared = List.concat_map Kernel.term_type_variables (instance.locale.parameters @ List.map snd instance.locale.assumptions) in
    (* The target may fix types in parameters unused by this instance.
       A template's own types stay apart from that complete context. *)
    let brought = variables @ assumed @ instance.arguments
                  @ List.map (fun (ty, _) -> Kernel.make_variable ("instance", ty)) instance.types in
    let substitution = List.map2 (fun argument parameter -> argument, Kernel.to_variable (Kernel.instantiate instance.types parameter))
        instance.arguments instance.locale.parameters in
    let typed = instance.types <> [] || List.exists (fun term -> Kernel.term_type_variables term <> []) brought in
    if only [chain] exporting && only (chain :: assumptions) localising then Some {hole; exporting; localising; shared; brought; typed; substitution} else None
  with Refusal.Refused _ -> None

let certify signature (goal : Tactics.goal) instance theorem =
  if not (Kernel.alpha_equal goal.w instance.obligation) then Refusal.refuse "interpretation has a different proof obligation";
  if not (Kernel.Signature.admits signature theorem)
     || not (List.for_all (Kernel.Signature.admits_term signature) instance.arguments) then
    Refusal.refuse "interpretation refers to a declaration outside its signature";
  List.iter (fun argument ->
      if not (Kernel.free_variables_within goal.ctx argument) then Refusal.refuse "interpretation argument escapes its parameter context")
    instance.arguments;
  if not (World.leq (support instance) goal.bound) then Refusal.refuse "interpretation argument exceeds the grade allowance";
  let proof = Tactics.finalise goal theorem in
  let premises = match instance.locale.assumptions with
    | [] -> []
    | assumptions -> Logic.conj_parts (List.length assumptions) proof in
  let variables = goal.ctx and assumed = List.map (fun (_, th) -> Kernel.conclusion th) goal.asl in
  {instance; premises; bridge = build_bridge instance premises ~variables ~assumed; variables; assumed}

type parts = {
  locale : t;
  arguments : Kernel.term list;
  premises : Kernel.thm list;
  variables : Kernel.term list;
  assumed : Kernel.term list;
}

let parts (interpretation : interpretation) =
  {locale = interpretation.instance.locale; arguments = interpretation.instance.arguments;
   premises = interpretation.premises; variables = interpretation.variables; assumed = interpretation.assumed}

let of_parts (parts : parts) =
  let instance = instantiate parts.locale parts.arguments in
  {instance; premises = parts.premises; variables = parts.variables; assumed = parts.assumed;
   bridge = build_bridge instance parts.premises ~variables:parts.variables ~assumed:parts.assumed}

let equivalent_interpretations left right =
  equivalent left.instance.locale right.instance.locale
  && List.length left.instance.arguments = List.length right.instance.arguments
  && List.for_all2 Kernel.alpha_equal left.instance.arguments right.instance.arguments
  && List.equal (fun (ty, (variable : Kernel.type_variable)) (ty', (variable' : Kernel.type_variable)) ->
         Kernel.type_equal ty ty' && Kernel.type_equal (variable :> Kernel.simple_type) (variable' :> Kernel.simple_type))
       left.instance.types right.instance.types
  && List.length left.premises = List.length right.premises
  && List.for_all2 equivalent_theorems left.premises right.premises

(** Rename the binders of [target] to those of [source] wherever the two
    terms have the same shape and the original name can capture nothing.
    Each pair of physically distinct nodes is restored once, so terms that
    share subterms are walked as the graphs they are. *)
let restore source target =
  let open Kernel in
  let rec bound variable = function
    | Abstraction (v, body, _) -> term_equal (var_term v) variable || bound variable body
    | Application (f, x, _) -> bound variable f || bound variable x
    | Variable _ | Constant _ -> false in
  let restored = Term_nodes.create 64 in
  let rec go source target =
    let known = Option.value ~default:[] (Term_nodes.find_opt restored target) in
    match List.assq_opt source known with
    | Some result -> result
    | None ->
        Work_budget.step ();
        let result = match source, target with
          | Abstraction (v, body, _), Abstraction (v', body', _) ->
              let body = go body body' in
              let name = v.Kernel.var_name and name' = v'.Kernel.var_name and ty = v'.Kernel.var_ty in
              let original = make_variable (name, ty) in
              if name = name' || is_free_in original body || bound original body then make_abstraction (Kernel.var_term v', body)
              else make_abstraction (original, substitute [original, v'] body)
          | Application (f, x, _), Application (f', x', _) -> make_application (go f f', go x x')
          | (Variable _ | Constant _ | Abstraction _ | Application _), (Variable _ | Constant _ | Abstraction _ | Application _) -> target in
        Term_nodes.replace restored target ((source, result) :: known);
        result in
  go source target

let restore_binders source theorem =
  let conclusion = Kernel.conclusion theorem in
  let renamed = restore source conclusion in
  if renamed == conclusion || Kernel.term_equal renamed conclusion then theorem
  else Kernel.equality_modus_ponens (Conversion.alpha conclusion renamed) theorem

let transport interpretation theorem =
  (* Validate the template independently of the selected instance. In
     particular, an unrelated theorem is not accepted because instantiation
     happened to make its premises coincide. *)
  check_template interpretation.instance.locale theorem;
  (* Only the locale's own type variables, those of its parameters, are
     instantiated. A type variable of the theorem's own that shares a name
     with one the instantiation brings in, as a fact about [κ] inherited by
     a locale over [permissioned_heap κ ν π] does, is renamed apart first,
     as a bound variable is from a substituted term's free variables:
     otherwise it would be identified with the locale's, and a later
     interpretation at [κ = location] would instantiate it too. *)
  let instance = interpretation.instance in
  let own = List.concat_map Kernel.term_type_variables
      (instance.locale.parameters @ List.map snd instance.locale.assumptions) in
  let brought = interpretation.variables @ interpretation.assumed @ instance.arguments
                @ List.map (fun (ty, _) -> Kernel.make_variable ("instance", ty)) instance.types in
  let theorem = Rewrite.types_apart_from ~shared:own brought theorem in
  let theorem = Kernel.instantiate_type_variables instance.types theorem in
  let theorem = Logic.specialise_list interpretation.instance.arguments theorem in
  List.fold_left Logic.modus_ponens theorem interpretation.premises

let transport_term interpretation term =
  let instance = interpretation.instance in
  if not (Kernel.free_variables_within instance.locale.parameters term) then
    Refusal.refuse "locale term has a free variable outside its parameters";
  let substitution = List.map2 (fun argument parameter -> argument, Kernel.to_variable (Kernel.instantiate instance.types parameter))
      instance.arguments instance.locale.parameters in
  Kernel.substitute substitution (Kernel.instantiate instance.types term)

let bridged ~generalised ~target interpretation =
  Option.is_some interpretation.bridge && not (Option.is_some target && generalised <> [])

type transport_stage = Exported | Opened | Localised

type prepared_transport = {
  template : Kernel.thm;
  statement : Kernel.term;
  bridge : bridge;
  target : t option;
  generalised : Kernel.term list;
}

let prepare_transport ?pristine ~generalised ~target (interpretation : interpretation) template =
  match interpretation.bridge with
  | Some bridge when bridged ~generalised ~target interpretation ->
      let instance = interpretation.instance in
      let theorem = if not bridge.typed then template else
          Kernel.instantiate_type_variables instance.types (Rewrite.types_apart_from ~shared:bridge.shared bridge.brought template) in
      let theorem = Kernel.instantiate_variables bridge.substitution theorem in
      (* What the template concludes after the instance's assumptions. *)
      let rec past count term = if count = 0 then term else past (count - 1) (snd (Syntax.destruct_implication term)) in
      let statement = past (List.length instance.assumptions) (Kernel.conclusion theorem) in
      let statement = match pristine with Some source -> restore source statement | None -> statement in
      {template = theorem; statement; bridge; target; generalised}
  | _ -> invalid_arg "Locale.derive: the interpretation has no bridge for this target"

let transport_prepared stage {template; statement; bridge; target; generalised} =
  let across bridged =
    Conversion.cut_hypothesis template (Kernel.instantiate_variables [statement, Kernel.to_variable bridge.hole] bridged) in
  match stage with
  | Opened -> across bridge.exporting
  | Localised -> across (if Option.is_some target then bridge.localising else bridge.exporting)
  | Exported ->
      let parameters = match target with Some target -> target.parameters | None -> generalised in
      Logic.generalise_list parameters (across bridge.exporting)

let derive stage ?pristine ~generalised ~target interpretation template =
  transport_prepared stage (prepare_transport ?pristine ~generalised ~target interpretation template)

let transport_exported = derive Exported
let transport_opened = derive Opened
let transport_localised = derive Localised
