[@@@warning "+4"]

(* The bundle [assms] repeats the statement's assumptions, each of which
   usually has a label of its own too. A display lists every fact once: under
   its own label where it has one, as [assms] otherwise, including where its
   own label has been shadowed and left it anonymous. *)
let bundled (goal : Tactics.goal) =
  let same a b = a == b || Syntax.compare_thm a b = 0 in
  let bundle = List.filter_map (fun (label, th) ->
      if label = Lemma_presentation.assumptions_bundle then Some th else None) goal.asl in
  if bundle = [] then goal.asl else
  let labelled th = List.exists (fun (label, other) ->
      label <> Lemma_presentation.assumptions_bundle && label <> "this" && label <> "" && same th other) goal.asl in
  List.filter (fun (label, th) ->
      if label = Lemma_presentation.assumptions_bundle then not (labelled th)
      else label <> "" || not (List.exists (same th) bundle) || labelled th) goal.asl

(* A fact a method introduced without a label, such as a premise [intro]
   discharged or a case hypothesis, is shown as the proof shows its own
   unnamed facts: as [‹fact N›], numbered oldest first after every such label
   already present, so that no two lines share a name. The label is only
   displayed; the fact is reached, as before, by chaining. *)
let unnamed_serial label =
  try Scanf.sscanf label "‹fact %d›%!" Fun.id with Scanf.Scan_failure _ | Failure _ | End_of_file -> 0

let label_unnamed facts =
  let next = ref (List.fold_left (fun highest (label, _) -> max highest (unnamed_serial label)) 0 facts) in
  List.rev facts
  |> List.map (fun (label, fact) -> if label <> "" then label, fact else (incr next; Printf.sprintf "‹fact %d›" !next, fact))
  |> List.rev

let assumptions goal = label_unnamed (bundled goal)

(* Two terms that display alike differ in a part the display hides, such as
   a dictionary: the first subterms where they part are shown, a dictionary
   spelled out as the instances and coercions it is built from, each by its
   own name, and two parts that still display alike with their types. *)
let distinction_between theory dictionaries ~fixed left right =
  let dictionary term = Dictionary_matching.is_dictionary dictionaries term in
  let rec part left right =
    if Kernel.alpha_equal left right then None
    else match left, right with
      | Kernel.Application (f, x, _), Kernel.Application (g, y, _) when not (dictionary left && dictionary right) ->
          (match part f g with Some _ as found -> found | None -> part x y)
      (* Bodies under binders of one type are compared at one bound
         variable, so that a dictionary inside a quantified statement is
         named rather than the whole abstraction. *)
      | Kernel.Abstraction (v, body, _), Kernel.Abstraction (w, body', _)
        when Kernel.type_equal v.var_ty w.var_ty ->
          part body (Kernel.substitute [Kernel.var_term v, w] body')
      | (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _), (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _) -> Some (left, right) in
  let rec spelled term =
    match Syntax.strip_applications term with
    | Kernel.Constant _ as head, arguments ->
        let name = fst (Syntax.destruct_constant head) in
        let short = match String.rindex_opt name '.' with
          | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1) | None -> name in
        let argument a = match spelled a with
          | Some text when snd (Syntax.strip_applications a) <> [] -> Some ("(" ^ text ^ ")")
          | found -> found in
        List.fold_left (fun text a -> match text, argument a with
            | Some text, Some a -> Some (text ^ " " ^ a) | _ -> None) (Some short) arguments
    | (Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _), _ -> None in
  let options = Printer.options (Theory.syntax theory) in
  let explicit term = match spelled term with
    | Some text when dictionary term -> "the dictionary " ^ text
    | _ -> Printer.diagnostic_term_in {options with fixed} (Theory.scope theory) term in
  let typed term shown =
    Printf.sprintf "%s : %s" shown (Printer.string_of_type_in options (Theory.scope theory) (Kernel.type_of term)) in
  match part left right with
  | None -> None
  | Some (left, right) ->
      let left_shown = explicit left and right_shown = explicit right in
      Some ((if left_shown <> right_shown then Printf.sprintf "%s against %s" left_shown right_shown
             else Printf.sprintf "%s against %s" (typed left left_shown) (typed right right_shown)),
            (left, right))

let distinction theory dictionaries ~fixed left right =
  Option.map fst (distinction_between theory dictionaries ~fixed left right)

let premise_mismatch theory ~fixed ~premise fact =
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let rigid term = List.for_all (fun v -> List.exists (Kernel.term_equal v) fixed) (Kernel.free_variables term) in
  let dictionary term = Dictionary_matching.is_dictionary dictionaries term in
  let quantified, statement = Syntax.strip_forall fact in
  (* A part of the fact headed by one of its own universals could still
     become the premise's, and a constant the premise's at another type
     instance could once their types are settled; any other part that
     meets a rigid part of the premise in a different shape cannot, and is
     a difference the display shows, which no dictionary explains. *)
  let instantiable term = match fst (Syntax.strip_applications term) with
    | Kernel.Variable _ as head -> List.exists (Kernel.term_equal head) quantified
    | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _ -> false in
  let visible = ref false in
  let rec part pattern target =
    if Kernel.alpha_equal pattern target then None
    else match pattern, target with
      | _ when dictionary pattern && dictionary target ->
          if rigid pattern then Some (pattern, target) else None
      | Kernel.Application (f, x, _), Kernel.Application (g, y, _) ->
          let left = part f g in
          let right = part x y in
          (match left with Some _ -> left | None -> right)
      | Kernel.Abstraction (_, body, _), Kernel.Abstraction (_, body', _) -> part body body'
      | Kernel.Constant _, Kernel.Constant _ when fst (Syntax.destruct_constant pattern) = fst (Syntax.destruct_constant target) -> None
      | (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _),
        (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _) ->
          if rigid pattern && not (instantiable target) then visible := true; None in
  let found = part premise statement in
  Option.bind (if !visible then None else found) (fun (left, right) ->
      Option.map (fun (parts, (left, right)) ->
          Printf.sprintf ": the fact is stated at another dictionary than the premise: they differ in %s%s"
            parts (Theory.hidden_constants_note theory [left; right]))
        (distinction_between theory dictionaries ~fixed left right))

(* A term and its type, the term spelt without the annotation the printer
   gives a part whose type nothing around it shows, since the type follows. *)
let typed_text theory ~fixed ?(spelt_as = fun term -> term) term =
  let options = Printer.options (Theory.syntax theory) in
  let type_text = Printer.string_of_type_in options (Theory.scope theory) (Kernel.type_of term) in
  let spelling = spelt_as term in
  let text = Printer.diagnostic_term_in {options with fixed} (Theory.scope theory) spelling in
  let annotation = " : " ^ Printer.string_of_type_in options (Theory.scope theory) (Kernel.type_of spelling) ^ ")" in
  let text = if String.length text > String.length annotation + 1 && text.[0] = '(' && String.ends_with ~suffix:annotation text
    then String.sub text 1 (String.length text - String.length annotation - 1) else text in
  text ^ " : " ^ type_text

(** A local claim whose constants inference left at a type variable of
    its own: nothing in the claim fixes the type of [[]] in [q ∧ P []], so
    it is [[] : list γ], a different term from the [[]] of any fact about
    [list β], and a proof meant to use those facts fails with nothing in
    the display to show why. *)
let open_types theory (claim : Statement.local) (diagnostic : Diagnostic.t) =
  let options = Printer.options (Theory.syntax theory) in
  let scope = Theory.scope theory in
  let open_in tm = List.exists (fun open_type -> Syntax.type_member open_type (Kernel.type_variables (Kernel.type_of tm))) claim.open_types in
  (* The constants whose own type the open type variable instantiates:
     the [[]] of [P []] first, an argument nothing around it types, and
     only failing those the heads it is a type argument of. *)
  let arguments = ref [] and heads = ref [] in
  let add found tm = if open_in tm && not (List.exists (Kernel.alpha_equal tm) !found) then found := tm :: !found in
  let rec scan tm = match tm with
    | Kernel.Application (f, x, _) ->
        (match x with
         | Kernel.Constant _ -> add arguments x
         | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ -> scan x);
        (match f with
         | Kernel.Constant _ -> add heads f
         | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ -> scan f)
    | Kernel.Abstraction (_, body, _) -> scan body
    | Kernel.Constant _ -> add arguments tm
    | Kernel.Variable _ -> () in
  List.iter (fun (_, p) -> scan p) (claim.premises @ claim.conclusions);
  match List.rev (if !arguments = [] then !heads else !arguments) with
  | [] -> diagnostic
  | found ->
      let shown = List.filteri (fun index _ -> index < 3) found |> List.map (fun tm -> typed_text theory ~fixed:[] tm) in
      let variables = String.concat ", " (List.map (Printer.string_of_type_in options scope) claim.open_types) in
      let note = Printf.sprintf
          "nothing in the claim fixes the type of %s: inference left %s open, a type of the claim's own that no fact of the proof is about; annotate the type meant"
          (String.concat ", " shown) variables in
      if List.exists (function
          | Diagnostic.Explanation text -> text = note
          | Expected_actual _ | Candidates _ | Goals _ | Proof_state _ -> false) diagnostic.details then diagnostic
      else {diagnostic with details = Diagnostic.Explanation note :: diagnostic.details}

(** The advice for an obtained or case parameter whose type inference left
    at type variables of the claim's own, naming the parameter, the type it
    was read at and those variables. *)
let undetermined_parameter theory variable open_types =
  let options = Printer.options (Theory.syntax theory) in
  let scope = Theory.scope theory in
  let name, ty = Syntax.destruct_variable variable in
  Printf.sprintf
    "nothing in the conditions fixes the type of the parameter %s, read as %s: inference left %s open, \
     a type of the claim's own that no fact of the proof is about; annotate %s with the type meant"
    name (Printer.string_of_type_in options scope ty)
    (String.concat ", " (List.map (Printer.string_of_type_in options scope) open_types)) name

(* The facts of the open locale, which every goal in it holds: its
   lemmas, not the statement's own premises or the proof's facts. A goal
   in a large locale holds tens of thousands of them, each tested. *)
let locale_fact theory = Theorem_identity.membership (List.concat_map snd (Theory.local_facts theory))

(** Rendering is shared by successful checkpoints and failed proof steps. *)
let goals ?(locale = false) ?(bytes = max_int) theory goals =
  let options = Printer.options (Theory.syntax theory) in
  let shown = if locale then fun _ -> true else let held = locale_fact theory in fun (_, theorem) -> not (held theorem) in
  let remaining = ref bytes in
  let bounded render value =
    let text = render value in
    let kept = Text.truncate ~bytes:(max 0 !remaining) text in
    remaining := max 0 (!remaining - String.length kept);
    kept in
  let rec listing render = function
    | [] -> []
    | _ when !remaining <= 0 -> []
    | item :: rest -> let item = render item in item :: listing render rest in
  listing (fun (goal : Tactics.goal) ->
      let display = if bytes = max_int then Printer.string_of_term_in else Printer.diagnostic_term_in in
      let term = display {options with fixed = goal.ctx} (Theory.scope theory) in
      (* The obligation comes first: a large context must not consume its
         display budget before the author sees what failed. *)
      let conclusion = bounded term goal.w in
      let variables = listing (fun variable ->
          fst (Syntax.destruct_variable variable), bounded
            (Printer.string_of_type_in options (Theory.scope theory)) (Kernel.type_of variable)) goal.ctx in
      let facts = List.filter shown (assumptions goal) in
      let assumptions = listing (fun (name, theorem) -> name, bounded term (Kernel.conclusion theorem)) facts in
      let assumptions = if List.length variables < List.length goal.ctx || List.length assumptions < List.length facts
        then assumptions @ ["…", "[remaining proof context omitted: diagnostic size limit]"] else assumptions in
      Diagnostic.{
      variables; assumptions; conclusion;
      grade = Format.asprintf "%a" Printer.pp_grade goal.bound;
    }) goals

(** An instance carries the grade of the proof of its laws, and every method
    used at that type inherits it.  That is the point of declaring instances
    rather than assuming them, and it is still surprising: the goal names a
    method, never the instance supplying it, so a refusal mentioning only a
    grade would say nothing about where the grade came from. *)
let instances theory (current : Tactics.goal list) =
  match current with
  | [] -> []
  | goal :: _ ->
      let syntax = Theory.syntax theory in
      let signature = Theory.signature theory in
      let used = ref [] in
      Term_nodes.visit (function
          | Kernel.Constant ({name; _}, _) -> if not (List.mem name !used) then used := name :: !used
          | Kernel.Variable _ | Application _ | Abstraction _ -> ())
        (goal.Tactics.w :: goal.Tactics.ctx @ List.map (fun (_, th) -> Kernel.conclusion th) goal.Tactics.asl);
      List.filter_map (fun (_, (instance : Class_registry.instance)) ->
          let name = Ident.to_string instance.Class_registry.name in
          if not (List.mem name !used) then None
          else
            let support = Kernel.constant_support signature name in
            if World.leq support goal.Tactics.bound then None
            else
              Some (Printf.sprintf
                      "%s proves the laws of %s at %s, so every method used there costs grade %s"
                      name
                      (Ident.to_string instance.Class_registry.type_class)
                      (Option.value ~default:"any carrier" instance.Class_registry.head)
                      (World_name.name support)))
        (Class_registry.instances syntax.Syntax_context.classes)

(** Rules about the goal's operations that a theory of the loaded ancestry
    registers but no import makes visible. Imports are not transitive, so a
    proof that relied on a dependency's own imports fails without naming
    what it lost; this note names it. A rule counts when every non-logical
    constant it mentions occurs in the goal at a type its own occurrence
    matches, so that a law of ℕ does not count for a goal about ℤ, nor a
    law of the pointwise operations on functions for a goal about their
    values. The dictionaries a rule is stated at do not count, as a law
    stated for a weaker class reaches the goal's carrier along another
    route, so [0 < 1] at a [linear_ordered_domain] counts for a goal at a
    [complete_ordered_field]. *)
let hidden_rules theory (current : Tactics.goal list) =
  match current with
  | [] -> []
  | goal :: _ ->
      let rec result ty = match Syntax.as_function_type ty with
        | Some (_, range) -> result range
        | None -> ty in
      (* The constants of some terms, each name with its distinct types. A
         dictionary's class is known to the theory that states it. *)
      let constants syntax terms =
        let dictionary ty = Option.is_some (Dictionary.class_of syntax (result ty)) in
        let found = Hashtbl.create 16 in
        Term_nodes.visit (function
            | Kernel.Constant (symbol, ty) ->
                let seen = Option.value ~default:[] (Hashtbl.find_opt found symbol.name) in
                if not (List.exists (Kernel.type_equal ty) seen) && not (Syntax.is_logical_symbol symbol)
                   && not (dictionary ty) then
                  Hashtbl.replace found symbol.name (ty :: seen)
            | Kernel.Variable _ | Application _ | Abstraction _ -> ()) terms;
        found in
      (* A goal in a large locale holds tens of thousands of facts, which
         mention few constants between them. *)
      let used = constants (Theory.syntax theory)
          (goal.Tactics.w :: goal.Tactics.ctx @ List.map (fun (_, th) -> Kernel.conclusion th) goal.Tactics.asl) in
      let occurs name ty =
        List.exists (fun used -> Option.is_some (Syntax.type_match_opt ty used []))
          (Option.value ~default:[] (Hashtbl.find_opt used name)) in
      let relevant syntax theorem =
        let mentioned = constants syntax [Kernel.conclusion theorem] in
        Hashtbl.length mentioned > 0
        && Hashtbl.fold (fun name types held -> held && List.for_all (occurs name) types) mentioned true in
      let found = List.filter_map (fun (name, (declared : Theory.t)) ->
          let count theorems = List.length (List.filter (relevant (Theory.syntax declared)) theorems) in
          let environment = Theory.environment declared in
          let kinds = List.filter (fun (n, _) -> n > 0) [
              count environment.algebra, "algebra law";
              count (Simp.simp_rules environment.simplifier), "simp rule";
              count (Rules.rules environment.reasoner), "reasoning rule"] in
          if kinds = [] then None
          else Some (Theory_name.to_string name ^ " (" ^ String.concat ", " (List.map (fun (n, kind) ->
              Printf.sprintf "%d %s%s" n kind (if n = 1 then "" else "s")) kinds) ^ ")")) (Theory.hidden theory) in
      match found with
      | [] -> []
      | found ->
          let shown = List.filteri (fun index _ -> index < 5) found in
          [ "theories in this one's ancestry that no import makes visible register rules about the goal's operations: "
            ^ String.concat ", " shown
            ^ (if List.length found > 5 then Printf.sprintf " and %d more" (List.length found - 5) else "")
            ^ "; import those the proof needs directly" ]

(** A goal asking for a witness of a variable that its statement never
    mentions, [∃x. ⊤]. It is left by applying a fact that fixes a variable
    occurring in neither its assumptions nor its conclusion: nothing
    determines the variable, and as a type may be empty the fact holds of it
    only given a witness. The note names the variable, since the goal alone
    does not say where it came from. *)
let unconstrained_witnesses theory (current : Tactics.goal list) =
  let options = Printer.options (Theory.syntax theory) in
  List.concat (List.mapi (fun index (goal : Tactics.goal) ->
      let variables, body = Syntax.strip_exists goal.w in
      let free = Kernel.free_variables body in
      match List.filter (fun variable -> not (List.exists (Kernel.alpha_equal variable) free)) variables with
      | [] -> []
      | unused ->
          let shown variable = Printer.diagnostic_term_in {options with fixed = goal.ctx} (Theory.scope theory) variable in
          [ Printf.sprintf "goal %d asks for a witness of %s, which its statement does not mention: a fact that fixes \
                            a variable occurring in neither its assumptions nor its conclusion holds of it only given a \
                            witness, since a type may be empty; instantiate the fact with [where] or [of], or give the \
                            witness"
              (index + 1) (String.concat ", " (List.map shown unused)) ]) current)

(** A goal whose two sides display alike but are not one term leaves the
    author nothing to see, so the note says where they part. *)
let alike_sides theory (current : Tactics.goal list) =
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let options = Printer.options (Theory.syntax theory) in
  List.concat (List.mapi (fun index (goal : Tactics.goal) ->
      match Syntax.as_equation goal.w with
      | Some (left, right) when not (Kernel.alpha_equal left right) ->
          let shown term = Printer.diagnostic_term_in {options with fixed = goal.ctx} (Theory.scope theory) term in
          if shown left <> shown right then []
          else (
            match distinction_between theory dictionaries ~fixed:goal.ctx left right with
            | Some (parts, (left, right)) ->
                [ Printf.sprintf "the sides of goal %d display alike but are different terms: they differ in %s%s"
                    (index + 1) parts (Theory.hidden_constants_note theory [left; right]) ]
            | None -> [])
      | _ -> []) current)

(** A goal, or a conjunct of one, that is an assumption but for the types
    of its parts, which assumption alone would otherwise have closed, may
    display as the assumption does, and leaves the author little to see:
    the note says where they part. *)
let alike_assumptions theory (current : Tactics.goal list) =
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let conjuncts limit term =
    let rec collect remaining found = function
      | [] -> List.rev found
      | _ when remaining = 0 -> List.rev found
      | term :: rest ->
          Work_budget.step ();
          match Syntax.as_conjunction term with
          | Some (left, right) -> collect remaining found (left :: right :: rest)
          | None -> collect (remaining - 1) (term :: found) rest in
    collect limit [] [term] in
  let find_conjunct f term =
    let seen = Term_nodes.create 32 in
    let rec search = function
      | [] -> None
      | term :: rest ->
          Work_budget.step ();
          if Term_nodes.mem seen term then search rest
          else begin
            Term_nodes.add seen term ();
            match Syntax.as_conjunction term with
            | Some (left, right) -> search (left :: right :: rest)
            | None ->
                match f term with Some _ as found -> found | None -> search rest
          end in
    search [term] in
  (* Terms alike but for their types: the names and shapes agree. *)
  let rec untyped_equal left right = match left, right with
    | Kernel.Constant (c, _), Kernel.Constant (d, _) -> c.name = d.name
    | Kernel.Variable { var_name = x; _ }, Kernel.Variable { var_name = y; _ } -> x = y
    | Kernel.Application (f, x, _), Kernel.Application (g, y, _) -> untyped_equal f g && untyped_equal x y
    | Kernel.Abstraction (v, b, _), Kernel.Abstraction (w, c, _) -> untyped_equal (Kernel.var_term v) (Kernel.var_term w) && untyped_equal b c
    | (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _), (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _) -> false in
  (* Where two terms part, arguments first: the [[]] of [P []] rather than
     the [P] whose type it fixes. *)
  let rec parting left right =
    if Kernel.alpha_equal left right then None
    else match left, right with
      | Kernel.Application (f, x, _), Kernel.Application (g, y, _) ->
          (match parting x y with Some _ as found -> found | None -> parting f g)
      | Kernel.Abstraction (_, b, _), Kernel.Abstraction (_, c, _) -> parting b c
      | (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _), (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _) -> Some (left, right) in
  (* The parts are alike but for their types, so one spelling serves both,
     each with its own type. *)
  let typed_pair fixed left right =
    typed_text theory ~fixed left ^ " against " ^ typed_text theory ~fixed ~spelt_as:(fun _ -> left) right in
  List.concat (List.mapi (fun index (goal : Tactics.goal) ->
      (* A fact by its own name rather than as the current fact. *)
      let named (label, _) = label <> "this" && not (String.starts_with ~prefix:"‹fact" label) in
      let facts = List.filteri (fun index _ -> index < 64) (assumptions goal) in
      let facts = List.filter named facts @ List.filter (fun fact -> not (named fact)) facts in
      let parts = conjuncts 16 goal.w in
      List.filter_map (fun part ->
          List.find_map (fun (label, th) ->
              find_conjunct (fun fact ->
                  let subject = if List.equal Kernel.term_equal parts [goal.w] then "" else " has a conjunct that" in
                  if Kernel.alpha_equal fact part then None
                  else if untyped_equal fact part then
                    Option.map (fun (left, right) ->
                        let differences =
                          if Dictionary_matching.is_dictionary dictionaries left then
                            Option.value ~default:(typed_pair goal.ctx left right)
                              (distinction theory dictionaries ~fixed:goal.ctx left right)
                          else typed_pair goal.ctx left right in
                        Printf.sprintf "goal %d%s is %s but for its types: they differ in %s"
                          (index + 1) subject label differences)
                      (parting part fact)
                  else if Dictionary.equal_up_to_coherence (Theory.syntax theory) fact part then
                    (* The same statement at dictionaries that differ only in
                       the route taken to the same instance: no rule the proof
                       can see reduces one to the other. *)
                    Option.bind (parting part fact) (fun (left, right) ->
                        Option.map (fun (differences, (left, right)) ->
                            Printf.sprintf "goal %d%s is %s but for the dictionaries it is stated at: they differ in %s%s"
                              (index + 1) subject label differences (Theory.hidden_constants_note theory [left; right]))
                          (distinction_between theory dictionaries ~fixed:goal.ctx left right))
                  else None)
                (Kernel.conclusion th)) facts) parts) current)

(* A refusal lists the goal's own premises and the proof's facts, not the
   open locale's lemmas: there may be dozens, each displayed and read back,
   and they say nothing about the step refused. *)
let locale_note theory (current : Tactics.goal list) =
  match current, Theory.local_fact_count theory with
  | [], _ | _, 0 -> []
  | _ :: _, 1 -> [ "1 fact of the open locale is held but not listed" ]
  | _ :: _, count -> [ Printf.sprintf "%d facts of the open locale are held but not listed" count ]

let attach theory current (diagnostic : Diagnostic.t) =
  if List.exists (function
      | Diagnostic.Proof_state _ -> true
      | Expected_actual _ | Candidates _ | Goals _ | Explanation _ -> false) diagnostic.details then diagnostic
  else
    let displayed = List.filteri (fun index _ -> index < 16) current in
    let notes = List.map (fun note -> Diagnostic.Explanation note)
        (instances theory displayed @ alike_sides theory displayed @ alike_assumptions theory displayed
         @ hidden_rules theory displayed @ unconstrained_witnesses theory displayed @ locale_note theory displayed) in
    let rendered = goals ~bytes:32768 theory displayed in
    let omitted = List.length current - List.length rendered in
    let notes = if omitted = 0 then notes else notes @ [Diagnostic.Explanation
        (Printf.sprintf "%d additional goals omitted from this diagnostic" omitted)] in
    {diagnostic with details = diagnostic.details @ notes @ [Diagnostic.Proof_state rendered]}
