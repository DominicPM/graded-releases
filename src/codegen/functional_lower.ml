[@@@warning "+4"]

open Graded
open Kernel
open Syntax
type expression = {evaluation_relation : term; node : node}
and node = Value of leaf | Match of matching
and leaf = {value : term; clause : int}
and matching = {scrutinee : term; test : bool; branches : branch list}
and branch = {constructor : term; fields : term list; names : string list; body : expression}
type t = {source : term; parameters : term list; names : string list; body : expression;
          correspondence : thm; equations : thm list; datatype_evidence : thm list;
          distinctness : Constructor_distinctness.t list;
          case_evidence : thm list; self_reference : bool; nodes : int}
type case_state = Case_started | Case_certified | Case_failed
type case_event = {constant : term; state : case_state; origin : Equation_bundle.origin option;
  implementation : (string * Equation_bundle.origin) option; requested_world : World.t;
  equation_worlds : World.t list; proof_worlds : World.t list; problems : Problem.t list}
type event = Compiling_patterns | Recovering | Proving_leaf of {leaf : int; clause : int} | Certified
  | Case_recovery of case_event
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Terms = Set.Make (struct type t = term let compare = term_compare end)
module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)
exception Refused of Problem.t
exception Event_failure of exn * Printexc.raw_backtrace
module Term_map = Map.Make (struct type t = term let compare = term_compare end)

let controlled_simpset control bound ss =
  Simp.configure ss
    {Search_control.default with max_steps = Search_control.maximum_steps control}
  |> fun ss -> Simp.with_control (Simp.with_bound ss bound) control

(* The facts of a correspondence proof, with the distinctness procedure of
   each datatype that derives its distinctness from an index: it proves the
   one rule an equation of two constructions needs, where the rules
   themselves would be all k (k - 1) of them. *)
let evidence_simpset control bound distinctness facts =
  List.fold_left Datatype.with_distinctness (Simp.addsimps Simp.basic_ss facts) distinctness
  |> controlled_simpset control bound

(* The bases, each once. *)
let add_basis bases (basis : Constructor_distinctness.t) =
  if List.exists (fun (known : Constructor_distinctness.t) -> term_equal known.index basis.index) bases then bases
  else basis :: bases

(* The name a binder takes when no source clause names it: the type's own
   name, such as [tree] or [light], rather than an initial. *)
let type_name ty = match ty with
  | Type_application (symbol, [_; _], _) when symbol_equal symbol function_symbol -> "f"
  | Type_application (symbol, _, _) ->
      let base = Ident.basename (Ident.of_string symbol.name) in
      if base <> "" && (match base.[0] with 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false)
      then Layout.snake_case base else "value"
  | Type_variable _ -> "value"

(* The source name of each decision-tree variable that the clauses binding it
   agree on: every leaf matches its clause's patterns against its arguments,
   and a variable pattern names the variable it meets. Clauses that name one
   variable differently leave it to its type's name. *)
let source_names (presentation : Match_spec.t) (compiled : Match_tree.t) =
  let votes = ref Term_map.empty in
  let name value written =
    if is_variable value && not (Match_tree.internal written) then
      votes := Term_map.update value (fun found -> Some (written :: Option.value ~default:[] found)) !votes in
  let rec pattern value = function
    | Match_spec.Variable (written, _) -> name value written
    | As (inner, (written, _)) -> name value written; pattern value inner
    | Constructor (_, patterns) ->
        let _, arguments = strip_applications value in
        if List.length arguments = List.length patterns then List.iter2 pattern arguments patterns
    | And (first, second) -> pattern value first; pattern value second
    | When (inner, _) -> pattern value inner
    | Or _ | Literal _ -> () in
  Array.iter (fun (leaf : Match_tree.leaf) ->
      let clause = Internal_error.nth presentation.clauses leaf.equation in
      if List.length clause.arguments = List.length leaf.arguments then
        List.iter2 pattern leaf.arguments clause.arguments) compiled.leaves;
  fun variable -> match Term_map.find_opt variable !votes |> Option.map (List.sort_uniq String.compare) with
    | Some [written] -> written
    | _ -> type_name (type_of variable)

(* A case handler's leading binders name its fields, unless one is internal. *)
let handler_names handler fields =
  (* Only an abstraction names a binder. *)
  let[@warning "-4"] rec binders count term = match count, term with
    | 0, _ -> []
    | count, Abstraction (variable, body, _) ->
        let written = variable.var_name in
        (if Match_tree.internal written then None else Some written) :: binders (count - 1) body
    | count, _ -> List.init count (fun _ -> None) in
  List.map2 (fun field written -> Option.value written ~default:(type_name (type_of field)))
    fields (binders (List.length fields) handler)

let case_event_json event =
  let module J = Graded_wire.Json in
  let origin (origin : Equation_bundle.origin) = J.Object ["label", J.String origin.label;
      "source", Option.fold ~none:J.Null ~some:Problem.location_json origin.source] in
  let worlds values = J.Array (List.map (fun world -> J.String (World_name.name world)) values) in
  J.Object ["symbol", Symbol_reference.json event.constant;
    "state", J.String (match event.state with Case_started -> "started" | Case_certified -> "certified" | Case_failed -> "failed");
    "evidenceScope", J.String "source-case-contractions";
    "origin", Option.fold ~none:J.Null ~some:origin event.origin;
    "implementation", Option.fold ~none:J.Null ~some:(fun (bundle, source) ->
      J.Object ["bundle", J.String bundle; "origin", origin source]) event.implementation;
    "requestedWorld", J.String (World_name.name event.requested_world);
    "equationWorlds", worlds event.equation_worlds; "proofWorlds", worlds event.proof_worlds;
    "problems", J.Array (List.map Problem.json event.problems)]

(* [⊢ ∀a b. (a = b) = (b = a)], at [I]. *)
let equation_symmetry =
  let alpha = make_type_variable "α" in
  let a = make_variable ("a", alpha) and b = make_variable ("b", alpha) in
  let flipped left right = Conversion.sym (Conversion.assumption (make_equation (left, right))) in
  Logic.generalise_list [a; b] (deduction_antisymmetry (flipped b a) (flipped a b))

(* [Γ ⊢ R result = target] for the relation [R] of an expression and the
   decision tree of the same shape, [Γ] being the path's equations, from
   [leaf index path statement] proving each leaf's statement under its own
   path. A split relates the result exactly when the branch its scrutinee's
   constructor selects does: forwards, each alternative gives the target
   through its own branch; backwards, the split's exhaustion selects the
   branch whose relation the target gives. No leaf ever sees another's
   alternatives, so it costs only its own path, and a split costs rules
   linear in its branches, each injecting into its disjunction. *)
let rec correspond control result target leaf path tree expression =
  Search_control.step control;
  let application = make_application (expression.evaluation_relation, result) in
  let rec disjuncts count term =
    if count <= 1 then [term] else
    let first, rest = destruct_disjunction term in first :: disjuncts (count - 1) rest in
  match tree, expression.node with
  | Match_tree.Leaf index, Value _ -> leaf index path (make_equation (application, target))
  | (Match_tree.Split split | Match_tree.Test split), Match matching
    when List.length split.branches = List.length matching.branches ->
      let reduced = Conversion.beta_conversion application in
      let disjunction = right_side (conclusion reduced) in
      let alternatives = disjuncts (List.length matching.branches) disjunction in
      (* [Γ ⊢ ∀xs. s = C xs ⇒ R_C result = target] for each branch [C xs]. *)
      let children = List.map2 (fun (subtree : Match_tree.branch) (branch : branch) ->
          let selected = make_equation (matching.scrutinee, make_applications (branch.constructor, branch.fields)) in
          let child = correspond control result target leaf (path @ [Conversion.assumption selected]) subtree.subtree branch.body in
          Logic.generalise_list branch.fields (Logic.discharge selected child)) split.branches matching.branches in
      let through index witnesses selected =
        Logic.modus_ponens (Logic.specialise_list witnesses (Internal_error.nth children index)) selected in
      let avoid = free_variables_of_list (target :: disjunction :: List.map conclusion path) in
      let forwards = Logic.disj_elim alternatives (Conversion.assumption disjunction) (fun index alternative ->
          let fields = List.length (Internal_error.nth matching.branches index).fields in
          Logic.choose_chain_fresh avoid fields alternative (fun witnesses body ->
              let selected, related = Logic.conjunct_pair body in
              equality_modus_ponens (through index witnesses selected) related)) 0 in
      let coverage = Logic.specialise matching.scrutinee split.interface.exhaustion in
      let backwards = Logic.disj_elim (disjuncts (List.length matching.branches) (conclusion coverage)) coverage
          (fun _ case ->
             let fields = List.length (fst (strip_exists (conclusion case))) in
             Logic.choose_chain_fresh avoid fields case (fun witnesses selected ->
                 let name = Extraction_proof.constructor_name (fst (strip_applications (right_side (conclusion selected)))) in
                 let index = List.find_index (fun (branch : branch) ->
                     Extraction_proof.constructor_name branch.constructor = name) matching.branches
                   |> Internal_error.expected "the selected constructor's branch" in
                 let related = equality_modus_ponens (Conversion.sym (through index witnesses selected)) (Conversion.assumption target) in
                 Logic.disj_inject alternatives index
                   (Logic.exists_chain (Internal_error.nth alternatives index) witnesses (Logic.conj selected related)))) 0 in
      transitivity reduced (deduction_antisymmetry backwards forwards)
  | (Match_tree.Leaf _ | Split _ | Test _), (Value _ | Match _) ->
      Internal_error.violated "functional correspondence: the decision tree and the recovered expression differ in shape"

(* Recover only cases occupying an entire decision leaf. In particular this
   does not move a case through an application, constructor or source lambda. *)
let recover_cases control world syntax mappings resolve emit theory recovered =
  let signature = Theory.signature theory and bound = world in
  let refuse = function
    | problem :: _ -> raise (Refused problem)
    | [] -> raise (Refused (Problem.make Problem.CaseSelection "original case resolution refused without a diagnostic")) in
  let nodes = ref 0 and case_evidence = ref [] and datatype_evidence = ref recovered.datatype_evidence
  and distinctness = ref recovered.distinctness in
  (* Each actual case operator is certified once, from the selection its
     first node resolves to, and its contractions enter the evidence once:
     every later node it heads with that selection meets the same ones. *)
  let certified = ref Term_map.empty in
  let avoid = ref recovered.parameters in
  let rec variables expression =
    Search_control.step control;
    match expression.node with
    | Value leaf -> avoid := free_variables leaf.value @ !avoid
    | Match matching ->
        avoid := free_variables matching.scrutinee @ !avoid;
        List.iter (fun branch -> avoid := branch.fields @ !avoid; variables branch.body) matching.branches in
  variables recovered.body;
  let _, output = List.fold_left (fun (_, ty) _ -> destruct_function_type ty)
      (prop_type, type_of recovered.source) recovered.parameters in
  let result = Extraction_proof.apart !avoid "case_result" output in
  avoid := result :: !avoid;
  let fresh ty =
    let field = Extraction_proof.apart !avoid "case_field" ty in
    avoid := field :: !avoid; field in
  let visit () = Search_control.step control; incr nodes in
  (* The recovered expression, decision subtree and value of each leaf
     whose value was recovered as cases. *)
  let expansions = ref [] in
  let types, terms = Mapping.case_protections mappings in
  let protected_types = List.fold_left (fun found ty -> visit (); Types.add ty () found) Types.empty types
  and protected_terms = List.fold_left (fun found term -> visit (); Terms.add term found) Terms.empty terms in
  let protections_present = not (Types.is_empty protected_types && Terms.is_empty protected_terms) in
  let rec protected_type ty =
    visit ();
    Types.mem ty protected_types || match ty with
    | Type_variable _ -> false
    | Type_application (_, arguments, _) -> List.exists protected_type arguments in
  let rec protected term =
    visit ();
    Terms.mem term protected_terms || protected_type (type_of term) || match term with
    | Constant _ | Variable _ -> false
    | Application (operator, operand, _) -> protected operator || protected operand
    | Abstraction (_, body, _) -> protected body in
  let relation scrutinee branches =
    make_abstraction (result, make_disjunctions (List.map (fun branch ->
        make_iterated_exists (branch.fields, make_conjunction (
            make_equation (scrutinee, make_applications (branch.constructor, branch.fields)),
            make_application (branch.body.evaluation_relation, result)))) branches)) in
  let rec value clause term =
    visit ();
    let head, arguments = strip_applications term in
    (* Only a constant head can have a notation. *)
    let[@warning "-4"] names = match head with
      | Constant (symbol, _) -> Notation.mixfixes syntax.Syntax_context.notation
          |> List.filter_map (fun item -> match Mixfix.case_constructors item with
              | Some (name, names) when name = symbol.name -> Some names | _ -> None)
          |> List.sort_uniq compare
      | _ -> [] in
    match names with
    | [names] when List.length arguments = List.length names + 1
        && (not protections_present || not (protected term)) ->
        let selected_source = ref None and failures = ref [] in
        let worlds equations = List.map (fun theorem -> Search_control.step control; (grade theorem)) equations in
        let notify state proof_worlds problems =
          let origin, implementation, equation_worlds = match !selected_source with
            | None -> None, None, []
            | Some (selected : Source_selection.receipt) ->
                Some selected.origin, selected.implementation, worlds selected.equations in
          emit (Case_recovery {constant = head; state; origin; implementation; requested_world = world;
              equation_worlds; proof_worlds; problems}) in
        let reject problems = failures := problems; refuse problems in
        notify Case_started [] [];
        let scrutinee = Internal_error.nth arguments (List.length names) in
        let selected, receipt, newly = try
          let selected = match resolve head with Ok selected -> selected | Error problems -> reject problems in
          if not (term_equal selected.Source_selection.constant head) then
            reject [Problem.make Problem.CaseBinding "the original selection names a different actual case operator"];
          selected_source := Some selected;
          let same (earlier : Source_selection.receipt) =
            List.equal (fun first last -> compare_thm first last = 0) earlier.equations selected.equations
            && Option.equal ( == ) earlier.context selected.context in
          let receipt, newly = match Term_map.find_opt head !certified with
            | Some (earlier, receipt) when same earlier -> receipt, false
            | Some _ | None ->
                let selection = match Equation_bundle.entry signature ~constant:selected.constant
                    ~equations:selected.equations ~origin:selected.origin with
                  | Ok selection -> selection | Error problems -> reject problems in
                let receipt = match Case_operator.certify ~control ~world ?context:selected.context
                    theory ~input:(type_of scrutinee) ~result:(type_of term) selection with
                  | Ok receipt -> receipt | Error problems -> reject problems in
                certified := Term_map.add head (selected, receipt) !certified;
                receipt, true in
          notify Case_certified (worlds (List.map (fun branch -> branch.Case_operator.contraction)
              (Case_operator.branches receipt))) [];
          selected, receipt, newly
        with Refused problem ->
          notify Case_failed [] (if List.is_empty !failures then [problem] else !failures);
          raise (Refused problem) in
        let branches, trees = Case_operator.branches receipt |> List.mapi (fun index branch ->
            let fields = List.map fresh branch.Case_operator.fields in
            let handler = Internal_error.nth arguments index in
            let applied = make_applications (handler, fields) in
            let reduction = Conversion.redepth_conversion ~control Conversion.beta_conversion applied in
            let body, subtree = value clause (right_side (conclusion reduction)) in
            {constructor = branch.constructor; fields; names = handler_names handler fields; body},
            {Match_tree.constructor = branch.constructor; fields; subtree}) |> List.split in
        let context_syntax = { (Theory.syntax (Option.value ~default:theory selected.context))
                               with Syntax_context.signature = signature } in
        let first = Internal_error.head (Case_operator.branches receipt) in
        let datatype = Datatype_registry.datatype_of_constructor context_syntax.datatypes
            (Ident.of_string (Extraction_proof.constructor_name first.constructor)) in
        let interface = {Match_tree.source = Match_tree.Datatype datatype;
            constructors = List.map (fun branch -> branch.constructor) branches;
            operator = Some (Extraction_proof.constructor_name head);
            exhaustion = Case_operator.exhaustion receipt} in
        if newly then begin
          case_evidence := List.rev_append (List.map (fun branch -> branch.Case_operator.contraction)
              (Case_operator.branches receipt)) !case_evidence;
          datatype_evidence := List.rev_append (Case_operator.datatype_evidence receipt) !datatype_evidence;
          Option.iter (fun basis -> distinctness := add_basis !distinctness basis) (Case_operator.distinctness receipt)
        end;
        {evaluation_relation = relation scrutinee branches; node = Match {scrutinee; test = false; branches}},
        Match_tree.Split {scrutinee; interface; branches = trees}
    | _ ->
        {evaluation_relation = make_abstraction (result, make_equation (result, term)); node = Value {value = term; clause}},
        Match_tree.Leaf clause
  and expression lowered =
    visit ();
    match lowered.node with
    | Value leaf ->
        let recovered, subtree = value leaf.clause leaf.value in
        (match recovered.node with
         | Match _ -> expansions := (recovered, subtree, leaf.value) :: !expansions
         | Value _ -> ());
        recovered
    | Match matching ->
        let branches = List.map (fun (branch : branch) -> {branch with body = expression branch.body}) matching.branches in
        {evaluation_relation = relation matching.scrutinee branches; node = Match {matching with branches}} in
  let body = expression recovered.body in
  if List.is_empty !case_evidence then recovered else begin
    let statement = make_equation (make_application (body.evaluation_relation, result),
        make_application (recovered.body.evaluation_relation, result)) in
    let facts = List.map (Rewrite.types_apart_from [statement]) (!case_evidence @ !datatype_evidence) in
    let ss = evidence_simpset control bound !distinctness facts in
    (* When a branch returns a field it binds, the one-point rule may
       eliminate the field through either of its equations, leaving the two
       sides equating the field and the result in opposite orientations.
       Equation symmetry, a permutative rule, then orients them alike. *)
    let oriented = Simp.addsimps ss [equation_symmetry] in
    let path_proof statement clause path =
        let guarded = List.fold_right (fun theorem result -> make_implication (conclusion theorem, result)) path statement in
        let proof = try Tactics.prove ~bound guarded
            (Tactics.then_ (Tactics.then_ (Tactics.repeat Tactics.disch_tac) (Simp.assumptions_full_simp_tactic ss []))
               (Simp.simp_tactic oriented []))
          with Refusal.Refused {reason = message; _} -> refuse [Problem.make Problem.CaseCorrespondence
              ("source clause " ^ string_of_int (clause + 1) ^ ", recovered case path: " ^ message)] in
        List.fold_left Logic.modus_ponens proof path in
    (* Each recovered leaf is proved to relate a result exactly when it is
       the leaf's value, along the leaf's own cases only, and the recovered
       relation is then the original one with those leaves replaced: proving
       the whole statement along every path would simplify the whole
       relation at each of them, quadratically in the size of the tree. *)
    let leaves = List.map (fun (expanded, subtree, value) ->
        Search_control.step control;
        let cases = expanded.evaluation_relation in
        let proved = correspond control result (make_equation (result, value))
            (fun clause path statement -> path_proof statement clause path) [] subtree expanded in
        let reduced = transitivity (Conversion.sym (Conversion.beta_conversion (make_application (cases, result)))) proved in
        cases, abstraction_congruence result reduced) !expansions in
    let replace term = match List.find_opt (fun (cases, _) -> term_equal cases term) leaves with
      | Some (_, theorem) -> theorem
      | None -> Conversion.no_conversion term in
    let equivalent = Conversion.apply_to_theorem
        (Conversion.once_depth_conversion ~control replace body.evaluation_relation) result in
    let original = Logic.specialise_list (recovered.parameters @ [result]) recovered.correspondence in
    let correspondence = transitivity equivalent original
        |> Logic.generalise_list (recovered.parameters @ [result]) in
    {recovered with body; correspondence; case_evidence = List.rev !case_evidence;
       datatype_evidence = !datatype_evidence; distinctness = !distinctness; nodes = !nodes}
  end

let compile ?control ?(world = World.intuitionistic) ?syntax ?original_selection ?(mappings = Mapping.empty)
    ?(on_event = fun _ -> ()) ?presentation ~equations theory source =
  let control = Search_control.resolve control in
  let signature = Theory.signature theory and bound = world in
  let refuse code message = raise (Refused (Problem.make code message)) in
  let emit event = try on_event event with exn -> raise (Event_failure (exn, Printexc.get_raw_backtrace ())) in
  Search_control.observe control @@ fun () -> try
    (* A constant, or one specialised at a closed dictionary prefix. *)
    (* Only a constant in the signature is lowered. *)
    let[@warning "-4"] symbol = match strip_applications source with
      | Constant (symbol, _), fixed when Signature.admits_term signature source
          && List.for_all (fun argument -> List.is_empty (free_variables argument)) fixed -> symbol
      | _ -> refuse Problem.Source "functional lowering requires an actual constant in this signature" in
    let evidence theorem =
      Search_control.step control;
      if not (Signature.admits signature theorem) then refuse Problem.EquationSignature "functional evidence belongs to another signature";
      if not (List.is_empty (hypotheses theorem) && List.is_empty (context theorem)) then
        refuse Problem.EquationOpen "functional evidence has hypotheses or variable context";
      if not (World.leq (grade theorem) bound) then refuse Problem.Grade "functional evidence exceeds the selected world or has unresolved identities" in
    if not (World.leq (term_support source) bound) then refuse Problem.Grade "functional source exceeds the selected world or has unresolved identities";
    if List.is_empty equations then refuse Problem.EquationEmpty "functional lowering needs explicit checked source equations";
    List.iter evidence equations;
    let snapshot = Theory.environment theory in
    let presentation = match presentation with
      | Some presentation -> presentation
      | None -> match Code_registry.find snapshot.code symbol with
        | Some entry -> Code_registry.validate signature entry; entry.presentation
        | None -> refuse Problem.Implementation ("no executable presentation for " ^ symbol.name) in
    if Ident.to_string presentation.name <> symbol.name then refuse Problem.Presentation "functional presentation names a different source declaration";
    let substitution = match type_match_opt presentation.signature (type_of source) []
      with Some shape -> shape | None -> refuse Problem.Presentation "functional presentation does not cover the source type instance" in
    if List.length presentation.clauses > 4096 then refuse Problem.PresentationLimit "functional presentation exceeds 4096 clauses";
    (* Charge the request for every node of the presentation before any
       pattern compilation, walking a work list of patterns and terms. *)
    let rec inspect = function
      | [] -> ()
      | `Term value :: pending ->
          Search_control.step control;
          inspect (match value with
              | Application (f, x, _) -> `Term f :: `Term x :: pending
              | Abstraction (_, body, _) -> `Term body :: pending
              | Constant _ | Variable _ -> pending)
      | `Pattern pattern :: pending ->
          Search_control.step control;
          inspect (match pattern with
              | Match_spec.Variable _ -> pending
              | Constructor (constructor, children) ->
                  `Term constructor :: List.map (fun child -> `Pattern child) children @ pending
              | And (a, b) | Or (a, b) -> `Pattern a :: `Pattern b :: pending
              | As (p, _) -> `Pattern p :: pending
              | When (p, condition) -> `Pattern p :: `Term condition :: pending
              | Literal literal -> `Term literal :: pending) in
    List.iter (fun (clause : Match_spec.clause) ->
        if List.length clause.arguments > 1024 then refuse Problem.Arity "functional presentation exceeds 1024 parameters";
        inspect (List.map (fun pattern -> `Pattern pattern) clause.arguments
                 @ List.map (fun guard -> `Term guard) (Option.to_list clause.guard) @ [`Term clause.body]))
      presentation.clauses;
    let clauses = List.map (fun (clause : Match_spec.clause) ->
        {Match_spec.arguments = List.map (Match_spec.map_types substitution) clause.arguments;
         guard = Option.map (instantiate substitution) clause.guard; body = instantiate substitution clause.body}) presentation.clauses in
    let presentation = {presentation with signature = type_of source; clauses} in
    let environment = Environment.create snapshot in
    let syntax = Option.value ~default:(Environment.syntax environment) syntax in
    let syntax = {syntax with Syntax_context.signature = signature} in
    emit Compiling_patterns;
    let compiled = try Match_tree.compile_match syntax ~control ~prefix:(List.length presentation.context) presentation
      with Refusal.Refused {reason = message; _} -> refuse Problem.Presentation message in
    emit Recovering;
    let actual term = substitute [source, to_variable compiled.function_] term in
    let result = Extraction_proof.apart (Extraction_proof.tree_variables compiled) "result" compiled.result in
    let name = source_names presentation compiled in
    let datatype_evidence = ref Types.empty and distinctness = ref [] and nodes = ref 0 in
    let rec lower tree =
      Search_control.step control; incr nodes;
      match tree with
      | Match_tree.Leaf index ->
          let value = actual compiled.leaves.(index).body in
          {evaluation_relation = make_abstraction (result, make_equation (result, value));
           node = Value {value; clause = compiled.leaves.(index).equation}}
      | Split split | Test split ->
          evidence split.interface.exhaustion;
          let branches = List.map (fun (branch : Match_tree.branch) ->
              {constructor = branch.constructor; fields = branch.fields; names = List.map name branch.fields;
               body = lower branch.subtree}) split.branches in
          let scrutinee = actual split.scrutinee in
          let ty = type_of scrutinee in
          if not (Types.mem ty !datatype_evidence) then begin
            let facts = Match_tree.case_facts split.interface ty in
            List.iter evidence facts.rules;
            Option.iter (fun basis ->
                List.iter evidence (Constructor_distinctness.premises basis);
                distinctness := add_basis !distinctness basis) facts.distinctness;
            datatype_evidence := Types.add ty facts.rules !datatype_evidence
          end;
          let alternatives = List.map (fun branch ->
              make_iterated_exists (branch.fields, make_conjunction (
                  make_equation (scrutinee, make_applications (branch.constructor, branch.fields)),
                  make_application (branch.body.evaluation_relation, result)))) branches in
          {evaluation_relation = make_abstraction (result, make_disjunctions alternatives);
           node = Match {scrutinee; test = (match tree with Test _ -> true | Leaf _ | Split _ -> false); branches}} in
    let body = lower compiled.tree in
    let datatype_evidence = List.concat_map snd (Types.bindings !datatype_evidence)
    and distinctness = List.rev !distinctness in
    (* Selected equations may overlap, as a code equation for one
       constructor before one for any argument does, and a leaf is reached
       through the first that matches: their disjoint instances rewrite a
       leaf only by its own clause, never by a later, more general one. *)
    let completed = Extraction_proof.complete_equations ~control syntax equations in
    let ss = evidence_simpset control bound distinctness (completed @ datatype_evidence) in
    let tree = Extraction_proof.map_tree actual compiled.tree in
    (* The constructor splits of the decision tree, by which a leaf left
       with an unsplit column may still be taken apart. *)
    let rec splits found = function
      | Match_tree.Leaf _ -> found
      | Split split -> List.fold_left (fun found (branch : Match_tree.branch) -> splits found branch.subtree)
                         (split :: found) split.branches
      | Test split -> List.fold_left (fun found (branch : Match_tree.branch) -> splits found branch.subtree)
                        found split.branches in
    (* The columns at which some selected equation takes its argument apart
       rather than binding it to a variable: splitting any other column
       cannot bring an application of the source to an equation, and would
       only multiply the leaf proofs. *)
    let distinguished, depth =
      let fixed = List.length (snd (strip_applications source)) in
      let rec left_sides term =
        Search_control.step control;
        match strip_forall term with
        | _ :: _, body -> left_sides body
        | [], _ -> match as_conjunction term, as_implication term with
          | Some (first, rest), _ -> left_sides first @ left_sides rest
          | None, Some (_, consequent) -> left_sides consequent
          | None, None -> Option.to_list (Option.map fst (as_equation term)) in
      let patterns = List.concat_map (fun theorem -> left_sides (conclusion theorem)) equations
        |> List.map (fun left -> List.filteri (fun index _ -> index >= fixed) (snd (strip_applications left))) in
      (* The deepest constructor pattern of any equation: a column exposed
         below that depth binds a variable in every equation. *)
      let rec nesting argument =
        Search_control.step control;
        if is_variable argument then 0
        else 1 + List.fold_left (fun deepest child -> max deepest (nesting child)) 0
                   (snd (strip_applications argument)) in
      List.filteri (fun index _ -> List.exists (fun arguments ->
          match List.nth_opt arguments index with
          | Some argument -> not (is_variable argument)
          | None -> false) patterns) compiled.columns,
      List.fold_left (fun deepest arguments -> List.fold_left (fun deepest argument ->
          max deepest (nesting argument)) deepest arguments) 0 patterns in
    let target = make_equation (result, make_applications (source, compiled.columns)) in
    let prove tree expression ss clause_of =
      let available = splits [] tree in
      (* A nested constructor pattern can leave the one-point rule
         eliminating a returned field through either of its equations, so
         that the two sides equate the field and the result in opposite
         orientations; equation symmetry, a permutative rule, then orients
         them alike, as in [recover_cases]. *)
      let oriented = Simp.addsimps ss [equation_symmetry] in
      correspond control result target (fun leaf path statement ->
          Search_control.step control;
          let clause = clause_of leaf in
          emit (Proving_leaf {leaf; clause});
          (* A clause overlapping later ones leaves a column unsplit at its
             leaf, while the selected equations, made disjoint, split it:
             the leaf is then proved for each constructor of that column,
             whose fields are named apart from the path, which may already
             have split another column of the same type. A nested pattern,
             as [Suc (Suc (Suc i))] is, makes the disjoint equations split
             those fields in turn, down to the deepest pattern: each column
             carries the depth at which it was exposed. *)
          let rec settle path columns =
            let guarded = List.fold_right (fun theorem result -> make_implication (conclusion theorem, result)) path statement in
            match Tactics.prove ~bound guarded
                    (Tactics.then_ (Tactics.then_ (Tactics.repeat Tactics.disch_tac) (Simp.assumptions_full_simp_tactic ss []))
                       (Simp.simp_tactic oriented [])) with
            | proof -> List.fold_left Logic.modus_ponens proof path
            | exception Refusal.Refused {reason = message; _} ->
                let unsplit column = not (List.exists (fun theorem -> term_equal (left_side (conclusion theorem)) column) path) in
                let split_on = List.find_map (fun (column, level) ->
                    if not (unsplit column) then None else
                    Option.map (fun split -> column, level, split) (List.find_opt (fun (split : Match_tree.split) ->
                        type_equal (type_of split.scrutinee) (type_of column)) available)) columns in
                match split_on with
                | None -> refuse Problem.FunctionalCorrespondence
                    (symbol.name ^ ", source clause " ^ string_of_int (clause + 1)
                     ^ ", decision leaf " ^ string_of_int (leaf + 1) ^ ": " ^ message)
                | Some (column, level, split) ->
                    Search_control.step control;
                    let remaining = List.filter (fun (other, _) -> not (term_equal other column)) columns in
                    let avoid = free_variables guarded in
                    let branch (branch : Match_tree.branch) =
                      let fields = List.fold_left (fun renamed field -> renamed @ [variant (renamed @ avoid) field]) [] branch.fields in
                      {branch with fields; subtree = Match_tree.Leaf leaf} in
                    (* The fields the case exposes, the right side of its
                       equation [column = C x₁ … xₙ], one level deeper. *)
                    let exposed cases = if level >= depth then [] else
                        List.concat_map (fun theorem ->
                            if not (term_equal (left_side (conclusion theorem)) column) then [] else
                            List.map (fun field -> field, level + 1)
                              (snd (strip_applications (right_side (conclusion theorem))))) cases in
                    Extraction_proof.cases_with_equations
                      (Split {split with scrutinee = column; branches = List.map branch split.branches})
                      statement (fun _ cases -> settle (path @ cases) (remaining @ exposed cases)) in
          settle path (List.map (fun column -> column, 1) distinguished)) [] tree expression
        |> Logic.generalise_list (compiled.columns @ [result]) in
    let correspondence, expanded = try
        prove tree body ss (fun leaf -> compiled.leaves.(leaf).equation), None
      with Refused problem when problem.Problem.code = Problem.FunctionalCorrespondence && Option.is_some original_selection ->
        (* A compiler presentation can be one clause containing checked case
           operators even when the selected equations split on constructors.
           Recover those exact case operators first, with a reflexive seed:
           its correspondence proves only the refinement from the recovered
           relation to the original relation, never a source equation. *)
        let seed = {source; parameters = compiled.columns; names = List.map name compiled.columns; body;
          correspondence = Logic.generalise_list (compiled.columns @ [result])
              (Conversion.reflexive (make_application (body.evaluation_relation, result)));
          equations; datatype_evidence; distinctness; case_evidence = []; self_reference = false; nodes = !nodes} in
        let expanded = recover_cases control world syntax mappings (Internal_error.expected "original_selection" original_selection) emit theory seed in
        if List.is_empty expanded.case_evidence then raise (Refused problem);
        let rec cases expression = match expression.node with
          | Value leaf -> Match_tree.Leaf leaf.clause
          | Match matching ->
              let branches = List.map (fun branch ->
                  {Match_tree.constructor = branch.constructor; fields = branch.fields; subtree = cases branch.body}) matching.branches in
              let first = Internal_error.head branches in
              let interface = Match_tree.interface_syntax syntax (type_of matching.scrutinee)
                  (Extraction_proof.constructor_name first.constructor) in
              let split = {Match_tree.scrutinee = matching.scrutinee; interface; branches} in
              if matching.test then Match_tree.Test split else Match_tree.Split split in
        let refined_ss = evidence_simpset control bound expanded.distinctness
            (completed @ expanded.datatype_evidence @ expanded.case_evidence) in
        let refined = prove (cases expanded.body) expanded.body refined_ss Fun.id in
        refined, Some expanded in
    evidence correspondence;
    let rec references = function
      | [] -> false
      | value :: pending ->
          Search_control.step control;
          if term_equal source value then true else match value with
          | Application (f, x, _) -> references (f :: x :: pending)
          | Abstraction (_, body, _) -> references (body :: pending)
          | Constant _ | Variable _ -> references pending in
    let result = match expanded with
      | None -> {source; parameters = compiled.columns; names = List.map name compiled.columns; body; correspondence; equations;
          datatype_evidence; distinctness; case_evidence = []; self_reference = references [body.evaluation_relation];
          nodes = !nodes}
      | Some expanded -> {expanded with correspondence; self_reference = references [expanded.body.evaluation_relation]} in
    let result = match original_selection, expanded with
      | Some resolve, None -> recover_cases control world syntax mappings resolve emit theory result
      | _ -> result in
    emit Certified;
    Ok result
  with Refused problem -> Error [problem]
     | Event_failure (exn, backtrace) -> Printexc.raise_with_backtrace exn backtrace
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.FunctionalProof message]

let refine ?control ?(world = World.intuitionistic) ?syntax ?(equations = []) theory recovered proposal =
  let control = Search_control.resolve control in
  let signature = Theory.signature theory and bound = world in
  let refuse code message = raise (Refused (Problem.make code message)) in
  Search_control.observe control @@ fun () -> try
    let evidence theorem =
      Search_control.step control;
      if not (Signature.admits signature theorem) then refuse Problem.EquationSignature "functional refinement evidence belongs to another signature";
      if not (List.is_empty (hypotheses theorem) && List.is_empty (context theorem)) then
        refuse Problem.EquationOpen "functional refinement evidence has hypotheses or variable context";
      if not (World.leq (grade theorem) bound) then refuse Problem.Grade "functional refinement evidence exceeds the selected world or has unresolved identities" in
    List.iter evidence (recovered.correspondence :: recovered.equations @ recovered.datatype_evidence
                        @ List.concat_map Constructor_distinctness.premises recovered.distinctness @ recovered.case_evidence @ equations);
    Retained_size.charge control [proposal];
    if not (Signature.admits_term signature proposal) then refuse Problem.ExpressionSignature "functional proposal belongs to another signature";
    let source_application = make_applications (recovered.source, recovered.parameters) in
    if not (type_equal (type_of proposal) (type_of source_application)) then refuse Problem.ExpressionType "functional proposal has a different result type";
    if not (List.for_all (fun variable -> term_member variable recovered.parameters) (free_variables proposal)) then
      refuse Problem.ExpressionScope "functional proposal has a free variable outside its parameters";
    if not (World.leq (term_support proposal) bound) then refuse Problem.Grade "functional proposal exceeds the selected world or has unresolved identities";
    let syntax = Option.value ~default:(Environment.syntax (Environment.create (Theory.environment theory))) syntax in
    let syntax = {syntax with Syntax_context.signature = signature} in
    let rec tree expression =
      Search_control.step control;
      match expression.node with
      | Value leaf -> Match_tree.Leaf leaf.clause
      | Match matching ->
          let constructor = match matching.branches with branch :: _ -> branch.constructor
            | [] -> refuse Problem.Case "functional match has no constructor branches" in
          let interface = Match_tree.interface_syntax syntax (type_of matching.scrutinee) (Extraction_proof.constructor_name constructor) in
          let branches = List.map (fun branch -> {Match_tree.constructor = branch.constructor;
              fields = branch.fields; subtree = tree branch.body}) matching.branches in
          let split = {Match_tree.scrutinee = matching.scrutinee; interface; branches} in
          if matching.test then Match_tree.Test split else Split split in
    let tree = tree recovered.body in
    let ss = evidence_simpset control bound recovered.distinctness
        (Extraction_proof.complete_equations ~control syntax recovered.equations @ recovered.datatype_evidence @ recovered.case_evidence @ equations) in
    let statement = make_equation (source_application, proposal) in
    let theorem = Extraction_proof.cases_with_equations tree statement (fun clause path ->
        Search_control.step control;
        let guarded = List.fold_right (fun theorem result -> make_implication (conclusion theorem, result)) path statement in
        let proof = try Tactics.prove ~bound guarded
            (Tactics.then_ (Tactics.repeat Tactics.disch_tac) (Simp.assumptions_full_simp_tactic ss []))
          with Refusal.Refused {reason = message; _} -> refuse Problem.FunctionalCorrespondence
              (Extraction_proof.constructor_name recovered.source ^ ", source clause " ^ string_of_int (clause + 1) ^ ": " ^ message) in
        List.fold_left Logic.modus_ponens proof path)
      |> Logic.generalise_list recovered.parameters in
    evidence theorem;
    Ok theorem
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.FunctionalProof message]

let materialize ?control ?(world = World.intuitionistic) ?syntax theory recovered =
  let control = Search_control.resolve control in
  let signature = Theory.signature theory and snapshot = Theory.environment theory in
  let syntax = Option.value ~default:(Environment.syntax (Environment.create snapshot)) syntax in
  let syntax = {syntax with Syntax_context.signature = signature} in
  let refuse code message = raise (Refused (Problem.make code message)) in
  Search_control.observe control @@ fun () -> try
    if not (Signature.admits signature recovered.correspondence) then
      refuse Problem.EquationSignature "functional materialization receipt belongs to another signature";
    let equations = ref Symbols.empty in
    let rec term expression =
      Search_control.step control;
      match expression.node with
      | Value leaf -> leaf.value
      | Match matching ->
          let constructor = match matching.branches with branch :: _ -> branch.constructor
            | [] -> refuse Problem.Case "functional match has no constructor branches" in
          let interface = Match_tree.interface_syntax syntax (type_of matching.scrutinee) (Extraction_proof.constructor_name constructor) in
          let name = match interface.operator with Some name -> name
            | None -> refuse Problem.Case "functional split has no declared source case-analysis combinator" in
          let branches = List.map (fun branch -> make_abstractions (branch.fields, term branch.body)) matching.branches in
          let result = fst (destruct_function_type (type_of expression.evaluation_relation)) in
          let proposal = Extraction_proof.apply_constant signature name (branches @ [matching.scrutinee]) result in
          let operator, _ = strip_applications proposal in
          let symbol = Syntax.symbol_of_constant operator in
          if not (Symbols.mem symbol !equations) then begin
            let entry = match Code_registry.find snapshot.code symbol with Some entry -> entry
              | None -> refuse Problem.Case ("source case combinator lacks checked executable equations: " ^ name) in
            Code_registry.validate signature entry;
            equations := Symbols.add symbol entry.equations !equations
          end;
          proposal in
    let proposal = term recovered.body in
    Result.map (fun theorem -> proposal, theorem) (refine ~control ~world ~syntax ~equations:(List.map snd (Symbols.bindings !equations)) theory recovered proposal)
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.FunctionalProof message]

(* A specification by quotient lifting, recovered without a presentation: one
   single-branch split on each projected parameter, binding its
   representative, and the specified result at the leaf. The correspondence
   needs no injectivity of the projection, only that every element is the
   class of a representative and the specification at every representative. *)
let lift ?control ?(world = World.intuitionistic) theory (lift : Source_quotient_lift.t) =
  let control = Search_control.resolve control in
  let signature = Theory.signature theory in
  let refuse code message = raise (Refused (Problem.make code message)) in
  Search_control.observe control @@ fun () -> try
    if not (Signature.admits signature lift.law && List.is_empty (hypotheses lift.law)
            && List.is_empty (context lift.law) && World.leq (grade lift.law) world) then
      refuse Problem.QuotientLift "the lifting specification is not closed and admitted in the selected world";
    let variables = Source_quotient_lift.variables lift in
    let avoid = ref (variables @ free_variables lift.result) in
    let fresh name ty = let variable = Extraction_proof.apart !avoid name ty in avoid := variable :: !avoid; variable in
    let parameters = List.map (function
        | Source_quotient_lift.Projected (quotient, _) -> fresh (type_name quotient.Source_quotient.ty) quotient.ty
        | Direct variable -> variable) lift.inputs in
    let application = make_applications (lift.source, parameters) in
    let result = fresh "result" (type_of application) in
    let nodes = ref 1 in
    let leaf = {evaluation_relation = make_abstraction (result, make_equation (result, lift.result));
                node = Value {value = lift.result; clause = 0}} in
    let body = List.fold_right2 (fun input parameter body -> match input with
        | Source_quotient_lift.Direct _ -> body
        | Projected (quotient, variable) ->
            Search_control.step control; incr nodes;
            let branch = {constructor = quotient.projection; fields = [variable];
                          names = [fst (destruct_variable variable)]; body} in
            {evaluation_relation = make_abstraction (result, make_disjunctions [make_iterated_exists ([variable],
                 make_conjunction (make_equation (parameter, make_application (quotient.projection, variable)),
                   make_application (body.evaluation_relation, result)))]);
             node = Match {scrutinee = parameter; test = false; branches = [branch]}}) lift.inputs parameters leaf in
    let projected = List.filter_map (fun (input, parameter) -> match input with
        | Source_quotient_lift.Projected (quotient, variable) -> Some (quotient, variable, parameter)
        | Direct _ -> None) (List.combine lift.inputs parameters) in
    let normal term = try Conversion.redepth_conversion ~control Conversion.beta_conversion term
      with Refusal.Refused _ -> reflexivity term in
    (* Under [pᵢ = qᵢ xᵢ], the call is the specified result, beta-normal. *)
    let computed equations =
      let congruence = List.fold_left2 (fun congruence input parameter ->
          application_congruence congruence (match input with
              | Source_quotient_lift.Projected _ ->
                  List.find (fun equation -> term_equal (left_side (conclusion equation)) parameter) equations
              | Direct _ -> reflexivity parameter)) (reflexivity lift.source) lift.inputs parameters in
      let specified = Logic.specialise_list variables lift.law in
      transitivity congruence (transitivity specified (normal lift.result)) in
    let applied = make_application (body.evaluation_relation, result) in
    let reduction = normal applied in
    let reduced = right_side (conclusion reduction) in
    (* The reduced relation: one existential and equation per projected
       parameter, then the result equation. *)
    let rec forward pending equations relation = match pending with
      | [] -> transitivity relation (Conversion.sym (computed equations))
      | (_, variable, _) :: pending ->
          let witness, inner = destruct_exists (conclusion relation) in
          let assumed = assume (substitute [variable, to_variable witness] inner) in
          Logic.choose variable relation
            (forward pending (Logic.left_conjunct assumed :: equations) (Logic.right_conjunct assumed)) in
    let rec backward called pending equations relation = match pending with
      | [] -> transitivity called (computed equations)
      | (quotient, variable, parameter) :: pending ->
          let witness, inner = destruct_exists relation in
          let _, rest = destruct_conjunction (substitute [variable, to_variable witness] inner) in
          let represented = Logic.specialise parameter quotient.Source_quotient.cases in
          let bound, body = destruct_exists (conclusion represented) in
          let equation = assume (substitute [variable, to_variable bound] body) in
          Logic.choose variable represented
            (Logic.exists relation variable (Logic.conj equation (backward called pending (equation :: equations) rest))) in
    let into_result called = equality_modus_ponens (Conversion.sym reduction) (backward called projected [] reduced) in
    let from_result relation = forward projected [] (equality_modus_ponens reduction relation) in
    let iff = Logic.prove_iff applied (make_equation (result, application)) from_result into_result in
    let correspondence = Logic.generalise_list (parameters @ [result]) iff in
    let cases = List.fold_left (fun found (quotient, _, _) ->
        if List.exists (fun known -> alpha_equal (conclusion known) (conclusion quotient.Source_quotient.cases)) found
        then found else quotient.cases :: found) [] projected |> List.rev in
    Ok {source = lift.source; parameters; names = List.map (fun parameter -> fst (destruct_variable parameter)) parameters;
        body; correspondence; equations = [lift.law]; datatype_evidence = cases; distinctness = []; case_evidence = [];
        self_reference = false; nodes = !nodes}
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.QuotientLift message]
