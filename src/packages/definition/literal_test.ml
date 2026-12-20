[@@@warning "+4"]

(** Closed decisions of the equality test between literals; see the
    interface. *)

open Kernel
open Syntax
open Conversion
open Logic

module Pairs = Hashtbl.Make (struct
    type t = term * term
    let equal (a, b) (c, d) = term_equal a c && term_equal b d
    let hash (a, b) = Hashtbl.hash (term_hash a, term_hash b)
  end)

module Terms = Hashtbl.Make (struct
    type t = term
    let equal = term_equal
    let hash = term_hash
  end)

(* What became of a premise of a literal's law of injectivity. *)
type premise =
  | Proved of thm
  | Hidden of string  (* It reaches what no import makes visible: the clause naming the owner. *)
  | Undecided

type cache = {
  syntax : Syntax_context.t;
  computation : Computation.environment;
  scope : Namespace.t;
  hidden : term list -> string;
  test : Literal_equality.t;
  equalities : thm Pairs.t;
  decisions : thm Pairs.t;
  laws : (string * int, thm option) Hashtbl.t;
  premises : premise Terms.t;
  evaluator : Computation.evaluator Lazy.t;
}

let cache syntax scope computation ~hidden test =
  (* A comparison of closed literals is decided intuitionistically: no
     stronger principle is let into it. *)
  let evaluator = lazy (Computation.evaluator computation (Tactics.mk_goal ~bound:World.intuitionistic truth_term) []) in
  { syntax; scope; computation; hidden; test; equalities = Pairs.create 64; decisions = Pairs.create 64; laws = Hashtbl.create 8;
    premises = Terms.create 64; evaluator }

let show cache term = Printer.string_of_term_in (Printer.options cache.syntax) cache.scope term

(** The registered constructor heading a term, with its datatype and
    arguments. *)
let constructor cache term =
  (* Only a constructor application can be taken apart here. *)
  match[@warning "-4"] strip_applications term with
  | Constant (symbol, _), arguments when Datatype_registry.is_constructor cache.syntax.datatypes symbol.name ->
      Some (symbol.name, Datatype_registry.datatype_of_constructor cache.syntax.datatypes (Ident.of_string symbol.name),
            arguments)
  | _ -> None

(** The first of the rules that rewrites [term] at its top. *)
let rewrite rules term =
  List.find_map (fun rule ->
      match Rewrite.top_rewrite_conversion rule term with
      | theorem -> Some theorem
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) rules

let is_truth term = term_equal term truth_term

let rec split destruct is term = if is term then let a, b = destruct term in a :: split destruct is b else [ term ]

(** [⊢ (a ∧ … ∧ z) = ⊤] or [= ⊥] from the decisions of the conjuncts. *)
let conjunction conjuncts decisions =
  let term = make_conjunctions conjuncts in
  match List.find_opt (fun decision -> not (is_truth (right_side (conclusion decision)))) decisions with
  | None -> to_equals_truth (list_conj (List.map from_equals_truth decisions))
  | Some refuted ->
      let parts = conj_parts (List.length conjuncts) (assumption term) in
      let index = List.find_index (fun decision -> decision == refuted) decisions |> Internal_error.expected "the refuted decision's position" in
      let absurd = modus_ponens (not_elim (from_equals_falsity refuted)) (Internal_error.nth parts index) in
      to_equals_falsity (not_intro (discharge term absurd))

let rec equality cache left right =
  let key = (left, right) in
  match Pairs.find_opt cache.equalities key with
  | Some decided -> decided
  | None ->
      let goal = make_equation (left, right) in
      let decided =
        if alpha_equal left right then to_equals_truth (reflexive left)
        else match computed cache left right with
        | Some decided -> decided
        | None ->
        match constructor cache left, constructor cache right with
          | Some (name, datatype, _), Some (name', _, _) when name = name' ->
              (match rewrite datatype.injective goal with
               | Some injective ->
                   let conjuncts = split destruct_conjunction is_conjunction (right_side (conclusion injective)) in
                   let decisions = List.map (fun conjunct ->
                       let a, b = destruct_equation conjunct in equality cache a b) conjuncts in
                   transitivity injective (conjunction conjuncts decisions)
               | None -> leaf cache goal)
          | Some (_, datatype, _), Some _ ->
              (match rewrite (Datatype_registry.distinct datatype) goal with
               | Some distinct when not (is_truth (right_side (conclusion distinct))) -> distinct
               | _ -> leaf cache goal)
          | _ -> leaf cache goal in
      Pairs.replace cache.equalities key decided;
      decided

(* The comparison decided as compute decides it, by computing the test
   itself, which compares two strings by their characters' codes as
   numerals; where the test does not compute to a truth value, the
   comparison is taken apart below. *)
and computed cache left right =
  try Computation.decide_equation (Lazy.force cache.evaluator) cache.test left right
  with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None

(* A comparison the structure does not settle: by the injectivity law of
   the literals' head, by linear arithmetic, or else by the simplifier,
   which writes a large natural numeral in successors before it compares. *)
and leaf cache goal =
  match injective cache goal with
  | Some decided -> decided
  | None ->
  match omega cache goal with
  | Some holds -> to_equals_truth holds
  | None ->
  match omega cache (make_negation goal) with
  | Some fails -> to_equals_falsity fails
  | None ->
      let decided = Simp.simp_conversion cache.computation.simplifier goal in
      let value = right_side (conclusion decided) in
      if is_truth value || term_equal value falsity_term then decided
      else Refusal.refuse ("literal patterns: cannot decide " ^ show cache goal)

(* [⊢ (h a₁ … aₖ = h b₁ … bₖ) = d] from a law [p₁ ⇒ … ⇒ (h x₁ … xₖ = h y₁ … yₖ) = (x₁ = y₁ ∧ … ∧ xₖ = yₖ)]
   of the simpset, its premises proved at the literals, and [d] the
   decision of the conjunction. A literal that is not a constructor, such as a
   character [char_of 97], is a function applied to literals that its law
   says it is injective on; the simplifier would first write a numeral
   argument in successors, out of the shape the law reads. *)
and injective cache goal =
  let left, right = destruct_equation goal in
  (* Only two constructor applications can be compared. *)
  match[@warning "-4"] strip_applications left, strip_applications right with
  | (Constant (head, _), (_ :: _ as arguments)), (Constant (head', _), arguments')
    when head.name = head'.name && List.length arguments = List.length arguments' ->
      Option.bind (law cache goal head.name (List.length arguments)) (fun law ->
          let premises, equation = strip_implications (conclusion law) in
          match Dictionary_matching.term_match_opt [] (left_side equation) goal with
          | None -> None
          | Some substitution ->
              let instance = instantiate_substitution substitution law in
              let premises, _ = strip_n_implications (List.length premises) (conclusion instance) in
              match establish cache premises instance with
              | Undecided -> None
              | Hidden note -> Refusal.refuse ("literal patterns: cannot decide " ^ show cache goal ^ note)
              | Proved injectivity ->
                  let conjuncts = split destruct_conjunction is_conjunction (right_side (conclusion injectivity)) in
                  let decisions = List.map (fun conjunct ->
                      let a, b = destruct_equation conjunct in equality cache a b) conjuncts in
                  Some (transitivity injectivity (conjunction conjuncts decisions)))
  | _ -> None

(* The law of injectivity of a head of [arity] arguments among the
   simpset's rules about equations, found by its statement. *)
and law cache goal name arity =
  match Hashtbl.find_opt cache.laws (name, arity) with
  | Some law -> law
  | None ->
      let shaped rule =
        let _, equation = strip_implications (conclusion rule) in
        match as_equation equation with
        | None -> false
        | Some (lhs, rhs) ->
            (match as_equation lhs with
             | None -> false
             | Some (l, r) ->
                 (* Only two constructor applications can be compared. *)
                 (match[@warning "-4"] strip_applications l, strip_applications r with
                  | (Constant (h, _), xs), (Constant (h', _), ys)
                    when h.name = name && h'.name = name && List.length xs = arity && List.length ys = arity ->
                      let variables = xs @ ys in
                      let rec distinct = function
                        | [] -> true
                        | v :: rest -> is_variable v && not (List.exists (alpha_equal v) rest) && distinct rest in
                      distinct variables
                      && alpha_equal rhs (make_conjunctions (List.map2 (fun x y -> make_equation (x, y)) xs ys))
                  | _ -> false)) in
      let rules = Simp.rules_for cache.computation.simplifier (head_name goal) in
      let found = List.find_opt (fun rule -> hypotheses rule = [] && shaped rule) rules in
      Hashtbl.replace cache.laws (name, arity) found;
      found

(* Each premise, closed at the literals, proved by linear arithmetic, at
   once or once its head predicate is unfolded by its definition; the
   first that is not stands for them all. *)
and establish cache premises instance =
  List.fold_left (fun proved premise ->
      match proved with
      | Hidden _ | Undecided -> proved
      | Proved proved ->
          let established = match Terms.find_opt cache.premises premise with
            | Some established -> established
            | None ->
                let established = arithmetic cache premise in
                Terms.replace cache.premises premise established;
                established in
          match established with
          | Proved holds -> Proved (modus_ponens proved holds)
          | Hidden _ | Undecided -> established)
    (Proved instance) premises

(* A closed statement of linear arithmetic, proved. *)
and omega cache statement =
  (* Intuitionistically, as for the evaluator; a resource limit or
     cancellation stops the decision rather than leaving it undecided. *)
  match Linear_arithmetic.omega_prove cache.computation.algebra [] (Tactics.mk_goal ~bound:World.intuitionistic statement) with
  | Ok proved -> Some proved
  | Error _ -> None
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

and arithmetic cache premise =
  let omega = omega cache in
  let unproved statement =
    match cache.hidden [ statement ] with
    | "" -> Undecided
    | note -> Hidden note in
  match omega premise with
  | Some proved -> Proved proved
  | None ->
      (* Only a constant applied to arguments can be the test. *)
      match[@warning "-4"] strip_applications premise with
      | Constant ({ name; _ }, _), _ :: _ ->
          let definitions = cache.computation.definitions (name ^ ".def") @ cache.computation.definitions (name ^ ".simps") in
          if definitions = [] then unproved premise
          else
            (match Simp.simp_conversion (Simp.addsimps Simp.empty_ss definitions) premise with
             | unfolded when not (term_equal (right_side (conclusion unfolded)) premise) ->
                 let statement = right_side (conclusion unfolded) in
                 (match omega statement with
                  | Some holds -> Proved (equality_modus_ponens (sym unfolded) holds)
                  | None -> unproved statement)
             | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> unproved premise)
      | _ -> unproved premise

(* [⊢ test l l' = truth] or [= falsity] from [reflected], which is
   [⊢ reflection (test l l') = ⊤] or [= ⊥], under its hypotheses. *)
let of_reflection cache left right reflected =
  let test = cache.test in
  let value = make_applications (test.test, [ left; right ]) in
  let holds = is_truth (right_side (conclusion reflected)) in
  let target = if holds then test.truth else test.falsity in
  let boolean = Datatype_registry.datatype_of_constructor cache.syntax.datatypes
      (Ident.of_string (fst (destruct_constant target))) in
  let coverage = specialise value boolean.cases in
  let disjuncts = split destruct_disjunction is_disjunction (conclusion coverage) in
  let goal = make_equation (value, target) in
  disj_elim disjuncts coverage (fun _ alternative ->
      let other = right_side (conclusion alternative) in
      if term_equal other target then alternative
      else
        (* The test's value is the other truth value, which reflects the
           opposite of what the comparison does. *)
        let opposite = if holds then test.falsity_reflects else test.truth_reflects in
        let at_other = transitivity (sym (apply_to_term test.reflection alternative)) reflected in
        let collapse = if holds then transitivity (sym opposite) at_other else transitivity (sym at_other) opposite in
        contradiction goal (equality_modus_ponens (sym collapse) truth)) 0

let decide cache left right =
  let key = (left, right) in
  match Pairs.find_opt cache.decisions key with
  | Some decided -> decided
  | None ->
      let reflected = transitivity (specialise_list [ left; right ] cache.test.law) (equality cache left right) in
      let decided = of_reflection cache left right reflected in
      Pairs.replace cache.decisions key decided;
      decided

let distinct cache value literal =
  let differ = to_equals_falsity (assumption (make_negation (make_equation (value, literal)))) in
  of_reflection cache value literal (transitivity (specialise_list [ value; literal ] cache.test.law) differ)

(* The value and literal a premise [test v l = c] compares, with whether [c]
   is the test's truth, when its test is that of [caches] at [v]'s type. *)
let literal_guard caches premise =
  match as_equation premise with
  | None -> None
  | Some (condition, outcome) ->
      (* The test applied to two arguments, [test v l]; the test itself may
         be a method applied to a dictionary. *)
      match as_application condition with
      | None -> None
      | Some (partial, literal) when free_variables literal = [] && is_application partial ->
          let value = snd (destruct_application partial) in
          Option.bind (caches (type_of value)) (fun cache ->
              let test = cache.test in
              if alpha_equal condition (make_applications (test.test, [ value; literal ]))
              && (term_equal outcome test.truth || term_equal outcome test.falsity)
              then Some (cache, value, literal, term_equal outcome test.truth) else None)
      | _ -> None

let restate caches theorem =
  let variables, statement = strip_forall (conclusion theorem) in
  let premises, _ = strip_implications statement in
  let opened = List.fold_left (fun th premise -> modus_ponens th (assumption premise))
      (specialise_list variables theorem) premises in
  (* A literal premise of a variable fixes it: [test x l = truth] is [x = l]. *)
  let substitution = List.fold_left (fun substitution premise ->
      match literal_guard caches premise with
      | Some (_, value, literal, true) when is_variable value && term_member value variables
                                          && not (List.exists (fun (_, v) -> term_equal (var_term v) value) substitution) ->
          substitution @ [ (literal, to_variable value) ]
      | _ -> substitution) [] premises in
  let opened = instantiate_theorem substitution opened in
  let premises = List.map (substitute substitution) premises in
  (* Each premise is then decided between literals, restated as a
     disequality, or kept. *)
  let kept, proved = List.fold_left (fun (kept, proved) premise ->
      let established = match literal_guard caches premise with
        | Some (cache, value, literal, _) when free_variables value = [] -> Some (decide cache value literal, [])
        | Some (cache, value, literal, false) ->
            let disequality = make_negation (make_equation (value, literal)) in
            Some (distinct cache value literal, [ disequality ])
        | _ -> None in
      match established with
      | Some (proof, replacement) ->
          if not (alpha_equal (conclusion proof) premise) then
            Refusal.refuse "literal patterns: a premise between literals does not hold";
          (kept @ replacement, modus_ponens (discharge premise proved) proof)
      | None -> (kept @ [ premise ], proved)) ([], opened) premises in
  let restated = List.fold_right discharge kept proved in
  let remaining = List.filter (fun v -> not (List.exists (fun (_, w) -> term_equal (var_term w) v) substitution)) variables in
  generalise_list remaining restated

let restate_all caches ~count equations =
  let parts = if count = 1 then [ equations ] else conj_parts count equations in
  list_conj (List.map (restate caches) parts)

let procedure_name = "literal_equality"

(* Whether a term is headed as a literal is: by a registered constructor,
   or by a function with a law of injectivity, as [char_of] is. *)
let headed cache term =
  (* Only a constant head can be a literal. *)
  match[@warning "-4"] strip_applications term with
  | Constant (symbol, _), arguments ->
      Datatype_registry.is_constructor cache.syntax.datatypes symbol.name
      || arguments <> [] && Option.is_some (law cache (make_equation (term, term)) symbol.name (List.length arguments))
  | _ -> false

let procedure caches _ term =
  match as_equation term with
  | None -> raise Simp.Not_applicable
  | Some (left, right) ->
      match caches (type_of left) with
      | Some cache when headed cache left && headed cache right
                        && free_variables left = [] && free_variables right = [] ->
          (try equality cache left right with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> raise Simp.Not_applicable)
      | _ -> raise Simp.Not_applicable

let test_procedure_name = "literal_test"

let test_procedure caches _ term =
  (* Only a constant of at least two arguments is reduced. *)
  match[@warning "-4"] strip_applications term with
  | Constant _, (_ :: _ :: _ as arguments) ->
      let left, right = match List.rev arguments with right :: left :: _ -> left, right | _ -> assert false in
      (match caches (type_of left) with
       | Some cache when free_variables left = [] && free_variables right = []
                         && alpha_equal term (make_applications (cache.test.test, [ left; right ]))
                         && headed cache left && headed cache right ->
           (try decide cache left right with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> raise Simp.Not_applicable)
       | _ -> raise Simp.Not_applicable)
  | _ -> raise Simp.Not_applicable
