[@@@warning "+4"]

(** Inductive and coinductive relations, as derived definitional principles.

    A relation is given by rules [∀xs. prem ⇒ r ts] (or [∀xs. r ts], or with
    curried premises [∀xs. A₁ ⇒ … ⇒ Aₙ ⇒ r ts]) with
    [r] a free variable; the other free variables of the rules are
    parameters, which the new constant takes as its first arguments.  The
    inductive relation is the least relation closed under the rules and the
    coinductive relation the greatest consistent with them, each introduced
    by a single term definition:

    {v
    c = λps as. ∀r. rules[r] ⇒ r as                         (inductive)
    c = λps as. ∃r. (∀bs. r bs ⇒ cases[r](bs)) ∧ r as       (coinductive)
    v}

    so both are conservative extensions at the support of their rules, and
    all their theorems are derived.  The relation may occur in a premise
    only positively: under conjunction, disjunction, the quantifiers,
    implication with a relation-free antecedent, and the monotone argument
    of a registered monotone operator, the universal predicate or relation
    lift of a registered container interface.

    Relations defined together are a group, the relation alone being the
    group of one: each is defined over every rule with every relation of the
    group quantified, [cⱼ = λps as. ∀r̄. rules[r̄] ⇒ rⱼ as], and its
    principles instantiate them all at once. *)

open Kernel
open Syntax
open Conversion
open Logic

(** An inductive or coinductive relation and its theorems. *)
type kind = Relation_spec.kind = Inductive | Coinductive

type t = {
  kind : kind;
  name : Ident.t;
  const : term;
  params : term list;
  rules : thm list;
  named_rules : (string * thm) list;  (** Labelled introduction rules of this relation. *)
  rules_thm : thm;
  induct : thm;
  strong_induct : thm option;
  cases : thm;
}

(** Relations defined together, and their joint principle. *)
type group = { relations : t list; mutual_induct : thm }

(** A rule: its universally quantified variables, its premises as written,
    their conjunction if there are any, the relation it concludes, by its
    position in the group, and the arguments of its conclusion. A rule may
    give its premises curried, [A₁ ⇒ … ⇒ Aₙ ⇒ r ts]; the construction reads
    them as the one premise [A₁ ∧ … ∧ Aₙ], and the rule theorems are stated
    as written. *)
type clause = { vars : term list; premises : term list; prem : term option; target : int; args : term list }

(** The antecedents of an implication chain and its final consequent:
    [A₁ ⇒ … ⇒ Aₙ ⇒ c] gives [[A₁; …; Aₙ]] and [c]. *)
let rec strip_implications tm =
  if is_implication tm then
    let antecedent, rest = destruct_implication tm in
    let antecedents, consequent = strip_implications rest in
    (antecedent :: antecedents, consequent)
  else ([], tm)

(** [Γ ⊢ A₁ ∧ … ∧ Aₙ ⇒ c] restated as the rule is written,
    [Γ ⊢ A₁ ⇒ … ⇒ Aₙ ⇒ c]. A single premise is already so. *)
let curry premises th =
  match premises with
  | [] | [ _ ] -> th
  | _ -> List.fold_right discharge premises (modus_ponens th (list_conj (List.map assumption premises)))

(** The converse of {!curry}: [Γ ⊢ A₁ ⇒ … ⇒ Aₙ ⇒ c] read as
    [Γ ⊢ A₁ ∧ … ∧ Aₙ ⇒ c]. *)
let uncurry premises th =
  match premises with
  | [] | [ _ ] -> th
  | _ ->
      let conjunction = make_conjunctions premises in
      discharge conjunction (List.fold_left modus_ponens th (conj_parts (List.length premises) (assumption conjunction)))

(** Every variable bound somewhere in a term. *)
let rec bound_vars tm =
  (* Only an abstraction binds a variable. *)
  match[@warning "-4"] tm with
  | Abstraction (v, b, _) -> var_term v :: bound_vars b
  | Application (f, x, _) -> bound_vars f @ bound_vars x
  | _ -> []

(** The first [count] argument types of a function type. *)
let rec argument_types count ty =
  if count = 0 then [] else
  let domain, result = destruct_function_type ty in
  domain :: argument_types (count - 1) result

(** The relations of a group, each with its number of arguments. *)
type relations = (term * int) list

(** The relation of a group at the head of a term, by its position. *)
let relation_at (rels : relations) head = List.find_index (fun (rel, _) -> term_equal head rel) rels

(** Whether a term mentions a relation of the group. *)
let mentions (rels : relations) tm = List.exists (fun (rel, _) -> is_free_in rel tm) rels

(** Replace every application [rᵢ u1 ... un] of a relation of the group in a
    term by [inst i [u1; ...; un]]. A partial application [rᵢ u1 ... uj],
    which only the argument of a registered monotone operator may hold,
    becomes [λx(j+1) ... xn. inst i [u1; ...; xn]], contracted where that is
    an eta redex, so that substituting a relation constant or variable keeps
    the form the rule is written in. *)
let rec subst_rel (rels : relations) inst tm =
  let head, args = strip_applications tm in
  match relation_at rels head with
  | Some index ->
      let rel, n = Internal_error.nth rels index in
      if List.length args = n then inst index args
      else
        let types = List.filteri (fun index _ -> index >= List.length args) (argument_types n (type_of rel)) in
        let avoid = free_variables tm in
        let rest = List.fold_left (fun rest ty -> rest @ [ variant (avoid @ rest) (make_variable ("argument", ty)) ]) [] types in
        let body = inst index (List.map (subst_rel rels inst) args @ rest) in
        let rec contract rest body = match List.rev rest with
          | last :: earlier when is_application body && term_equal (operand body) last
                                 && not (is_free_in last (operator body)) -> contract (List.rev earlier) (operator body)
          | _ -> make_abstractions (rest, body) in
        contract rest body
  | None ->
      (* Only an application has subterms to substitute into. *)
      match[@warning "-4"] tm with
      | Application (f, x, _) -> make_application (subst_rel rels inst f, subst_rel rels inst x)
      | Abstraction (v, b, _) -> make_abstraction (var_term v, subst_rel rels inst b)
      | _ -> tm

(** {1 Monotone operators}

    A registered monotone operator is a constant one of whose arguments may
    mention the relation, positively: the universal predicate or relation
    lift of a registered container interface, as [List.all] is. Its law
    [⊢ ∀vs. (∀x̄. P x̄ ⇒ Q x̄) ⇒ op a[P] ⇒ op a[Q]] states that strengthening
    that argument pointwise strengthens the application. *)

type operator = {
  head : string;  (** The constant's canonical name. *)
  arity : int;  (** The number of arguments it is applied to. *)
  position : int;  (** The monotone argument, counting from zero. *)
  binders : int;  (** The number of arguments of the monotone argument. *)
  law : thm;
}

(** A monotonicity law read as an operator, or [None] if it does not have
    the expected form. *)
let operator law =
  try
    let _, body = strip_forall (conclusion law) in
    let premise, rest = destruct_implication body in
    let source, target = destruct_implication rest in
    let head, sources = strip_applications source and other, targets = strip_applications target in
    let binders, pointwise = strip_forall premise in
    let weaker, _ = destruct_implication pointwise in
    let p, _ = strip_applications weaker in
    if not (is_constant head && term_equal head other && List.length sources = List.length targets) then None
    else
      match List.find_index (fun (a, b) -> not (term_equal a b)) (List.combine sources targets) with
      | Some position when term_equal (Internal_error.nth sources position) p ->
          Some { head = fst (destruct_constant head); arity = List.length sources; position;
                 binders = List.length binders; law }
      | _ -> None
  with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None

(** The monotone operators registered by container interfaces. *)
let operators environment =
  List.concat_map (fun (entry : Container_interface_registry.entry) -> List.filter_map operator entry.monotone)
    (Container_interface_registry.entries (Environment.container_interfaces environment))

(** The registered operators applying to a term, by argument position: the
    term is an application of their constant to their arity. *)
let applying operators tm =
  let head, args = strip_applications tm in
  if not (is_constant head) then []
  else
    let name = fst (destruct_constant head) in
    List.filter (fun operator -> operator.head = name && operator.arity = List.length args) operators

(** [arg x̄], beta-reduced, for fresh variables [x̄] named apart from [avoid]:
    the body of a monotone argument, in which its relation is applied. The
    variables take the names of the argument's own binders where it has
    them. *)
let instance avoid count arg =
  let types = argument_types count (type_of arg) in
  let names = List.map (fun v -> fst (destruct_variable v)) (fst (strip_abstractions arg)) in
  let name index = Option.value ~default:"x" (List.nth_opt names index) in
  let xs = List.fold_left (fun xs ty ->
      xs @ [ variant (avoid @ xs) (make_variable (name (List.length xs), ty)) ]) [] types in
  xs, right_side (conclusion (beta_normalise_conversion (make_applications (arg, xs))))

(** [⊢ source ⇒ target] by an operator's law, given [⊢ ∀x̄. p x̄ ⇒ q x̄] for
    its arguments at its position in [source] and [target]. *)
let by_law operator source target pointwise =
  let variables, body = strip_forall (conclusion operator.law) in
  let _, statement = destruct_implication body in
  let terms, types = Matching.first_order [] statement (make_implication (source, target)) in
  let law = instantiate_type_variables types operator.law in
  let instances = List.map (fun v ->
      let v' = instantiate types v in
      match replacement terms v, replacement terms v' with
      | Some term, _ | None, Some term -> term
      | None, None -> v') variables in
  let law = specialise_list instances law in
  let premise, _ = destruct_implication (conclusion law) in
  Conversion_proof.by_normal (make_implication (source, target)) (modus_ponens law (Conversion_proof.by_normal premise pointwise))

(** Monotonicity: [mono operators rels inst1 inst2 leaf t] proves
    [t[inst1] ==> t[inst2]] for a template [t] in which the relations of the
    group occur only positively, given [leaf i us : inst1 i us ==> inst2 i us]
    for the applications of the [i]th relation. An argument of a registered
    monotone operator is strengthened pointwise, and the operator's law
    carries the strengthening through. *)
let rec mono operators rels inst1 inst2 leaf t =
  let t1 = subst_rel rels inst1 t and t2 = subst_rel rels inst2 t in
  let sub = mono operators rels inst1 inst2 leaf in
  if not (mentions rels t) then discharge t1 (assumption t1)
  else
    let head, args = strip_applications t in
    match relation_at rels head with
    | Some index -> leaf index args
    | None ->
    if is_conjunction t then
      let l, r = destruct_conjunction t in
      let a1, a2 = conjunct_pair (assumption t1) in
      discharge t1 (conj (modus_ponens (sub l) a1) (modus_ponens (sub r) a2))
    else if is_disjunction t then
      let l, r = destruct_disjunction t in
      let l1 = subst_rel rels inst1 l and r1 = subst_rel rels inst1 r in
      let l2 = subst_rel rels inst2 l and r2 = subst_rel rels inst2 r in
      discharge t1
        (disj_cases (assumption t1)
           (left_disjunction (modus_ponens (sub l) (assumption l1)) r2)
           (right_disjunction l2 (modus_ponens (sub r) (assumption r1))))
    else if is_implication t && not (mentions rels (fst (destruct_implication t))) then
      let a, b = destruct_implication t in
      discharge t1 (discharge a (modus_ponens (sub b) (modus_ponens (assumption t1) (assumption a))))
    else
      (* Only a universal or implication is stripped; anything else is discharged. *)
      match[@warning "-4"] connective t with
      | Forall (y, b) -> discharge t1 (generalise y (modus_ponens (sub b) (specialise y (assumption t1))))
      | Exists (y, b) ->
          let b1 = subst_rel rels inst1 b in
          discharge t1 (choose y (assumption t1) (exists t2 y (modus_ponens (sub b) (assumption b1))))
      | _ ->
          (* Each argument that mentions a relation is replaced in turn,
             from its first instance to its second, by its operator's law. *)
          let applying = applying operators t in
          let avoid = free_variables_of_list [ t; t1; t2 ] in
          let step (theorem, current) (index, arg) =
            if not (mentions rels arg) then (theorem, current)
            else
              match List.find_opt (fun operator -> operator.position = index) applying with
              | None -> invalid_arg "inductive: a premise outside the fragment check_positive admits"
              | Some operator ->
                  let head, arguments = strip_applications current in
                  let next = make_applications (head, List.mapi (fun i a ->
                      if i = index then subst_rel rels inst2 arg else a) arguments) in
                  let xs, body = instance avoid operator.binders arg in
                  let pointwise = generalise_list xs (sub body) in
                  (modus_ponens (by_law operator current next pointwise) theorem, next) in
          let theorem, _ = List.fold_left step (assumption t1, t1) (List.mapi (fun i a -> (i, a)) args) in
          discharge t1 theorem

(** The names of a group's relations, as a reader is told them: [even] or
    [even or odd]. *)
let relation_names rels = String.concat " or " (List.map (fun (rel, _) -> fst (destruct_variable rel)) rels)

(** Validate the supported positive fragment before declaring anything,
    naming the premise and the part of it that leaves the fragment. *)
let check_positive operators show (rels : relations) premise =
  let outside tm =
    Refusal.refuse ("inductive: the premise " ^ show premise ^ " is not monotone in "
              ^ relation_names (List.filter (fun (rel, _) -> is_free_in rel tm) rels) ^ ": " ^ show tm
              ^ " uses it other than under conjunction, disjunction, a quantifier, an implication whose"
              ^ " antecedent does not mention it or a registered monotone operator") in
  let rec check tm =
    if not (mentions rels tm) then ()
    else
      let head, args = strip_applications tm in
      match relation_at rels head with
      | Some index ->
          let rel, n = Internal_error.nth rels index in
          if List.length args <> n || List.exists (mentions rels) args then
            Refusal.refuse ("inductive: the premise " ^ show premise ^ " applies " ^ fst (destruct_variable rel) ^ " as " ^ show tm
                      ^ ", but it takes exactly " ^ string_of_int n ^ (if n = 1 then " argument" else " arguments")
                      ^ ", none mentioning " ^ relation_names rels)
      | None ->
      if is_conjunction tm || is_disjunction tm then (
        let l, r = if is_conjunction tm then destruct_conjunction tm else destruct_disjunction tm in
        check l; check r)
      else if is_implication tm && not (mentions rels (fst (destruct_implication tm))) then check (snd (destruct_implication tm))
      else if is_forall tm then check (snd (destruct_forall tm))
      else if is_exists tm then check (snd (destruct_exists tm))
      else
        match applying operators tm with
        | [] -> outside tm
        | applying ->
            List.iteri (fun index arg ->
                if mentions rels arg then
                  match List.find_opt (fun operator -> operator.position = index) applying with
                  | Some operator -> check (snd (instance (free_variables tm) operator.binders arg))
                  | None -> outside tm) args
  in
  check premise

(** A relation of a group: its variable, its number of arguments, and fresh
    variables for them. *)
type member = { rel : term; arity : int; avars : term list }

(** The analysis of a set of rules shared by both principles. *)
type analysis = {
  members : member list;  (** The relations, in the order of the group. *)
  params : term list;  (** The parameters. *)
  clauses : clause list;  (** The rules. *)
  rules_tm : term;  (** The beta-normal conjunction of the rules. *)
  operators : operator list;  (** The registered monotone operators. *)
}

let relations an : relations = List.map (fun m -> (m.rel, m.arity)) an.members

let relation_variables an = List.map (fun m -> m.rel) an.members

(** The positions of the rules that conclude the [j]th relation. *)
let own an j = List.concat (List.mapi (fun i cl -> if cl.target = j then [ i ] else []) an.clauses)

(** A rejection quotes the user's own rule, so its variables are fixed for
    the reader and are printed as written. *)
let show environment term =
  Printer.string_of_term { (Printer.options (Environment.syntax environment)) with fixed = free_variables term } term

(** The last component of a relation variable's name, by which a header
    names it. *)
let basename v = match Ident.of_string_opt (fst (destruct_variable v)) with
  | Some name -> Ident.basename name
  | None -> fst (destruct_variable v)

(** Refuse a rule that concludes a relation other than those a header
    declares. *)
let check_concluded ~show declared tm concluded =
  let written = basename concluded in
  let same relation = String.equal (basename relation) written in
  let header = match declared with
    | _ when List.exists same declared -> " at another type than the header declares"
    | [ relation ] -> ", not " ^ basename relation ^ ", the relation the header declares"
    | _ -> ", not " ^ String.concat " or " (List.map basename declared) ^ ", the relations the header declares" in
  Refusal.refuse ("inductive: the rule " ^ show tm ^ " concludes " ^ written ^ header)

(** Analyse rules: find the relations, parameters and clauses, and check the
    side conditions. Without [relations] the group is the one relation that
    the first rule concludes; with them it is those, as a header declares
    them, and every rule must conclude one of them. *)
let analyse ~show ~operators ?parameters ?relations rules =
  let rules = right_side (conclusion (beta_normalise_conversion rules)) in
  let clause_tms = strip_conjunctions rules in
  let conclusion tm = snd (strip_implications (snd (strip_forall tm))) in
  let concluded tm = fst (strip_applications (conclusion tm)) in
  let first = concluded (Internal_error.head clause_tms) in
  if not (is_variable first) then
    Refusal.refuse ("inductive: the rule " ^ show (Internal_error.head clause_tms) ^ " does not conclude an application of the relation");
  let rels = match relations with
    | None -> [ first ]
    | Some declared ->
        List.iter (fun tm ->
            let head = concluded tm in
            if is_variable head && not (term_member head declared) then check_concluded ~show declared tm head) clause_tms;
        declared in
  let rec domains ty =
    if type_equal ty prop_type then []
    else match as_function_type ty with
      | Some (a, b) -> a :: domains b
      | None -> Refusal.refuse "inductive: the relation must be a predicate"
  in
  let arg_tys = List.map (fun rel -> domains (snd (destruct_variable rel))) rels in
  let group = List.map2 (fun rel tys -> (rel, List.length tys)) rels arg_tys in
  let free_params = List.filter (fun v -> not (term_member v rels)) (free_variables rules) in
  let params = match parameters with
    | None -> free_params
    | Some params ->
        List.iteri (fun index parameter ->
            if not (is_variable parameter) then Refusal.refuse ("inductive: the parameter " ^ show parameter ^ " is not a variable");
            if term_member parameter (List.filteri (fun other _ -> other < index) params) then
              Refusal.refuse ("inductive: the parameter " ^ fst (destruct_variable parameter) ^ " is listed more than once");
            if term_member parameter rels then
              Refusal.refuse ("inductive: the relation " ^ fst (destruct_variable parameter) ^ " cannot also be a parameter")) params;
        List.iter (fun v ->
            if not (term_member v params) then
              Refusal.refuse ("inductive: the variable " ^ fst (destruct_variable v)
                        ^ " is free in the rules, but it is neither a parameter nor bound by its rule")) free_params;
        params in
  let bvs = bound_vars rules in
  List.iter (fun v ->
      if term_member v bvs then
        Refusal.refuse ("inductive: the rules bind " ^ fst (destruct_variable v) ^ ", which shadows "
                  ^ (if term_member v rels then "the relation" else "a parameter"))) (rels @ params);
  let dest_clause tm =
    let vars, body = strip_forall tm in
    let premises, concl_tm = strip_implications body in
    let prem = if premises = [] then None else Some (make_conjunctions premises) in
    let head, args = strip_applications concl_tm in
    let target = match relation_at group head with
      | Some target when List.length args = snd (Internal_error.nth group target) -> target
      | None when List.length group > 1 ->
          Refusal.refuse ("inductive: the rule " ^ show tm ^ " must conclude one of " ^ relation_names group
                    ^ " applied to all its arguments")
      | found ->
          let relation, arity = Internal_error.nth group (Option.value ~default:0 found) in
          Refusal.refuse ("inductive: the rule " ^ show tm ^ " must conclude " ^ fst (destruct_variable relation) ^ " applied to all its "
                    ^ string_of_int arity ^ (if arity = 1 then " argument" else " arguments")) in
    if List.exists (mentions group) args then
      Refusal.refuse ("inductive: the rule " ^ show tm ^ " mentions " ^ relation_names group ^ " in the arguments of its conclusion")
    else { vars; premises; prem; target; args }
  in
  let clauses = List.map dest_clause clause_tms in
  List.iteri (fun j rel ->
      if not (List.exists (fun cl -> cl.target = j) clauses) then
        Refusal.refuse ("inductive: no rule concludes " ^ fst (destruct_variable rel))) rels;
  List.iter (fun cl -> Option.iter (check_positive operators show group) cl.prem) clauses;
  let avoid = params @ free_variables rules @ bvs in
  let fresh tys =
    snd (List.fold_left
           (fun (avoid, acc) (i, ty) ->
             let a = variant avoid (make_variable ("a" ^ string_of_int i, ty)) in
             (a :: avoid, acc @ [ a ]))
           (avoid, [])
           (List.mapi (fun i ty -> (i, ty)) tys)) in
  let members = List.map2 (fun rel tys -> { rel; arity = List.length tys; avars = fresh tys }) rels arg_tys in
  { members; params; clauses; rules_tm = rules; operators }

(** The same analysis with the relation variables replaced by [fresh],
    variables free in no rule and distinct from the argument variables, so
    that the declared constants need not share their names with bound
    variables. *)
let rename_relations an fresh =
  let rename tm = substitute (List.map2 (fun fresh m -> (fresh, to_variable m.rel)) fresh an.members) tm in
  { an with members = List.map2 (fun rel m -> { m with rel }) fresh an.members; rules_tm = rename an.rules_tm;
            clauses = List.map (fun cl -> { cl with premises = List.map rename cl.premises;
                                                   prem = Option.map rename cl.prem }) an.clauses }

(** The case of a rule at the argument variables of the relation it
    concludes: the conjunction of the argument equations, conjoined with the
    premise, existentially quantified over the rule's variables, with the
    relations replaced by [inst]. *)
let case_term an inst cl =
  let eqs = List.map2 (fun a t -> make_equation (a, t)) (Internal_error.nth an.members cl.target).avars cl.args in
  let eqs = if eqs = [] then [] else [ make_conjunctions eqs ] in
  let prem = match cl.prem with Some p -> [ subst_rel (relations an) inst p ] | None -> [] in
  make_iterated_exists (cl.vars, make_conjunctions (eqs @ prem))

(** The cases of every relation of the group, with the relations replaced by
    one instantiation, at the relations' argument variables. Built once per
    instantiation, so that a use at particular arguments only substitutes
    them. *)
type cases = {
  case_lists : term list array;  (** One entry per relation: its rules' cases. *)
  disjunctions : term array;  (** The disjunction of each entry. *)
  arguments : term list array;  (** Each relation's argument variables. *)
}

let relation_cases an inst =
  let case_lists = Array.of_list (List.mapi (fun j _ ->
      List.map (fun i -> case_term an inst (Internal_error.nth an.clauses i)) (own an j)) an.members) in
  { case_lists; disjunctions = Array.map make_disjunctions case_lists;
    arguments = Array.of_list (List.map (fun m -> m.avars) an.members) }

let at_arguments cases j us =
  substitute (List.combine us (List.map to_variable cases.arguments.(j)))

(** The cases of the [j]th relation at argument terms [us], one for each
    rule that concludes it. *)
let case_list_at cases j us = List.map (at_arguments cases j us) cases.case_lists.(j)

(** The disjunction of {!case_list_at}. *)
let cases_at cases j us = at_arguments cases j us cases.disjunctions.(j)

(** Prove the case of the [i]th rule at the rule's own arguments from its
    premise. *)
let prove_case an cases i prem_th =
  let cl = Internal_error.nth an.clauses i in
  let ds = case_list_at cases cl.target cl.args in
  let eqs = if cl.args = [] then [] else [ list_conj (List.map reflexive cl.args) ] in
  let body = list_conj (eqs @ Option.to_list prem_th) in
  let local = Internal_error.expected "the position" (List.find_index (Int.equal i) (own an cl.target)) in
  disj_inject ds local (exists_chain (Internal_error.nth ds local) cl.vars body)

(** Congruence: from [|- a_k = t_k] for each argument derive [c ts = c as]. *)
let congruence c eqs =
  List.fold_left (fun acc eq -> application_congruence acc (sym eq)) (reflexive c) eqs

(** Define the constant [name] from [body] and return its definition and
    the constant applied to the parameters. *)
let define environment an name body =
  let def = Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable (name, type_of body), body))) in
  (def, make_applications (left_side (conclusion def), an.params))

(** [⊢ c us = body[us]] from the definition [⊢ c = λxs. body].  The body is
    already beta-normal and the arguments land only where they cannot form a
    redex, so reducing the binders suffices; normalising the whole body would
    revisit every rule once for each rule. *)
let unfold def us =
  let applied = List.fold_left apply_to_theorem def us in
  if us = [] then applied else conversion_rule (operand_conversion list_beta_conversion) applied

(** The least relations closed under the rules, with their rules and
    induction: what a construction needs that never takes a member apart.
    Each relation of the group is defined over all the rules,
    [cⱼ = λps as. ∀r₁ … rₘ. rules[r̄] ⇒ rⱼ as], so that its induction
    instantiates every relation at once; for one relation this is
    [c = λps as. ∀r. rules[r] ⇒ r as]. *)
let construct_closure environment names an =
  let rels = relations an and rel_vars = relation_variables an in
  let definitions = List.map2 (fun name m ->
      define environment an (Ident.to_string name)
        (make_abstractions (an.params @ m.avars,
                            make_iterated_forall (rel_vars, make_implication (an.rules_tm, make_applications (m.rel, m.avars))))))
      names an.members in
  let consts = List.map snd definitions in
  let unfold j ts = unfold (fst (Internal_error.nth definitions j)) (an.params @ ts) in
  let inst_c j us = make_applications (Internal_error.nth consts j, us) and inst_r j us = make_applications (Internal_error.nth rel_vars j, us) in
  let inducts = List.mapi (fun j m ->
      let c_as = inst_c j m.avars in
      let r_as = modus_ponens (specialise_list rel_vars (equality_modus_ponens (unfold j m.avars) (assumption c_as))) (assumption an.rules_tm) in
      generalise_list rel_vars (discharge an.rules_tm (generalise_list m.avars (discharge c_as r_as)))) an.members in
  let rule_hyps = conj_parts (List.length an.clauses) (assumption an.rules_tm) in
  let subs = List.map (fun induct -> modus_ponens (specialise_list rel_vars induct) (assumption an.rules_tm)) inducts in
  let prove_rule cl rule_th =
    let prem_c = Option.map (subst_rel rels inst_c) cl.prem in
    let r_rule = uncurry cl.premises (specialise_list cl.vars rule_th) in
    let r_ts =
      match (cl.prem, prem_c) with
      | Some p, Some pc ->
          let lift = mono an.operators rels inst_c inst_r (fun j us -> specialise_list us (Internal_error.nth subs j)) p in
          modus_ponens r_rule (modus_ponens lift (assumption pc))
      | _ -> r_rule
    in
    let c_ts = equality_modus_ponens (sym (unfold cl.target cl.args)) (generalise_list rel_vars (discharge an.rules_tm r_ts)) in
    let premises_c = List.map (subst_rel rels inst_c) cl.premises in
    generalise_list cl.vars (match prem_c with Some pc -> curry premises_c (discharge pc c_ts) | None -> c_ts)
  in
  let rule_ths = List.map2 prove_rule an.clauses rule_hyps in
  consts, inducts, rule_ths

(** The joint principle of a group from the principles of its relations,
    [⊢ ∀r̄. hyp ⇒ ∀as. …], each concluding for its own relation:
    [⊢ ∀r̄. hyp ⇒ (∀as. …) ∧ … ∧ (∀as. …)]. *)
let joint rel_vars hyp principles =
  let parts = List.map (fun principle -> modus_ponens (specialise_list rel_vars principle) (assumption hyp)) principles in
  generalise_list rel_vars (discharge hyp (list_conj parts))

(* [strong] asks for strong induction too, which only a declared relation
   publishes: the relations of a construction never need it. *)
let construct_inductive ~strong environment names an =
  let consts, inducts, rule_ths = construct_closure environment names an in
  let rels = relations an in
  let inst_c j us = make_applications (Internal_error.nth consts j, us) in
  let rule_at i prem_th =
    let cl = Internal_error.nth an.clauses i in
    let r = uncurry (List.map (subst_rel rels inst_c) cl.premises) (specialise_list cl.vars (Internal_error.nth rule_ths i)) in
    match prem_th with Some th -> modus_ponens r th | None -> r
  in
  (* Cases, forwards: induction with every relation strengthened by its
     cases. *)
  let constant_cases = relation_cases an inst_c in
  let star j us = make_conjunction (inst_c j us, cases_at constant_cases j us) in
  let weaken j us = discharge (star j us) (left_conjunct (assumption (star j us))) in
  let star_rule i cl =
    let prem_s = Option.map (subst_rel rels star) cl.prem in
    let prem_c =
      match (cl.prem, prem_s) with
      | Some p, Some ps -> Some (modus_ponens (mono an.operators rels star inst_c weaken p) (assumption ps))
      | _ -> None
    in
    let th = conj (rule_at i prem_c) (prove_case an constant_cases i prem_c) in
    let premises_s = List.map (subst_rel rels star) cl.premises in
    generalise_list cl.vars (match prem_s with Some ps -> curry premises_s (discharge ps th) | None -> th)
  in
  let star_rules = list_conj (List.mapi star_rule an.clauses) in
  let stars = List.mapi (fun j m -> make_abstractions (m.avars, star j m.avars)) an.members in
  (* Strong induction: induction with every relation strengthened by
     membership, [λus. cₖ us ∧ rₖ us], whose rules are the strong rules
     with the membership of each conclusion given by its rule. *)
  let strong_induct = if not strong then (fun _ _ -> None) else
    let rel_vars = relation_variables an in
    let inst_r j us = make_applications (Internal_error.nth rel_vars j, us) in
    let both j us = make_conjunction (inst_c j us, inst_r j us) in
    let member j us = discharge (both j us) (left_conjunct (assumption (both j us))) in
    let strong_rules = make_conjunctions (List.map (fun cl ->
        make_iterated_forall (cl.vars, List.fold_right (fun premise body -> make_implication (subst_rel rels both premise, body))
                                         cl.premises (inst_r cl.target cl.args))) an.clauses) in
    let strong_hyps = conj_parts (List.length an.clauses) (assumption strong_rules) in
    let both_rule i cl strong_hyp =
      let premises_b = List.map (subst_rel rels both) cl.premises in
      let prem_b = Option.map (subst_rel rels both) cl.prem in
      let r_ts = uncurry premises_b (specialise_list cl.vars strong_hyp) in
      let th = match (cl.prem, prem_b) with
        | Some p, Some pb ->
            let prem_c = modus_ponens (mono an.operators rels both inst_c member p) (assumption pb) in
            conj (rule_at i (Some prem_c)) (modus_ponens r_ts (assumption pb))
        | _ -> conj (rule_at i None) r_ts in
      generalise_list cl.vars (match prem_b with Some pb -> curry premises_b (discharge pb th) | None -> th)
    in
    let both_rules = list_conj (List.mapi (fun i cl -> both_rule i cl (Internal_error.nth strong_hyps i)) an.clauses) in
    let boths = List.mapi (fun j m -> make_abstractions (m.avars, both j m.avars)) an.members in
    fun j m ->
      let c_as = inst_c j m.avars in
      let induct_both = beta_rule (specialise_list boths (Internal_error.nth inducts j)) in
      let r_as = right_conjunct (modus_ponens (specialise_list m.avars (modus_ponens induct_both both_rules)) (assumption c_as)) in
      Some (generalise_list rel_vars (discharge strong_rules (generalise_list m.avars (discharge c_as r_as)))) in
  let relation j m =
    let c = Internal_error.nth consts j in
    let c_as = inst_c j m.avars in
    (* Cases, backwards: each case gives the relation by its rule. *)
    let d_as = constant_cases.disjunctions.(j) in
    let back =
      disj_elim constant_cases.case_lists.(j) (assumption d_as)
        (fun local dth ->
          let i = Internal_error.nth (own an j) local in
          let cl = Internal_error.nth an.clauses i in
          choose_chain (List.length cl.vars) dth (fun body_th ->
              let has_eqs = m.arity > 0 and has_prem = cl.prem <> None in
              let parts = conj_parts ((if has_eqs then 1 else 0) + if has_prem then 1 else 0) body_th in
              let eqs = if has_eqs then conj_parts m.arity (Internal_error.head parts) else [] in
              let prem = if has_prem then Some (Internal_error.nth parts (List.length parts - 1)) else None in
              equality_modus_ponens (congruence c eqs) (rule_at i prem)))
        0
    in
    let induct_star = beta_rule (specialise_list stars (Internal_error.nth inducts j)) in
    let forth = right_conjunct (modus_ponens (specialise_list m.avars (modus_ponens induct_star star_rules)) (assumption c_as)) in
    let cases_th = generalise_list m.avars (implication_antisymmetry_rule (discharge c_as forth) (discharge d_as back)) in
    let rules = List.map (Internal_error.nth rule_ths) (own an j) in
    { kind = Inductive; name = Internal_error.nth names j; const = c; params = an.params; rules;
      named_rules = []; rules_thm = list_conj rules; induct = Internal_error.nth inducts j; strong_induct = strong_induct j m;
      cases = cases_th }
  in
  { relations = List.mapi relation an.members; mutual_induct = joint (relation_variables an) an.rules_tm inducts }

(** Eliminate the outer existentials of [th], one for each of [vars], taking
    each variable as its own witness, and pass the assumed body to [cont]. *)
let rec choose_as vars th cont =
  match vars with
  | [] -> cont th
  | v :: rest ->
      let y, body = destruct_exists (conclusion th) in
      choose v th (choose_as rest (assumption (substitute [ (v, to_variable y) ] body)) cont)

(** The greatest relations consistent with the rules. Each relation of the
    group is the union of every family of relations consistent with them,
    [cⱼ = λps as. ∃r₁ … rₘ. (⋀ₖ ∀bs. rₖ bs ⇒ casesₖ[r̄](bs)) ∧ rⱼ as]. *)
let construct_coinductive environment names an =
  let rels = relations an and rel_vars = relation_variables an in
  let count = List.length an.members in
  let inst_r j us = make_applications (Internal_error.nth rel_vars j, us) in
  let relation_variable_cases = relation_cases an inst_r in
  let templates = Array.to_list relation_variable_cases.disjunctions in
  let avoid = an.params @ List.concat_map (fun m -> m.avars) an.members @ free_variables an.rules_tm @ bound_vars an.rules_tm in
  let consistent vars = make_conjunctions (List.mapi (fun j m ->
      let bs = vars m in
      make_iterated_forall (bs, make_implication (inst_r j bs, cases_at relation_variable_cases j bs))) an.members) in
  let hyp_b = consistent (fun m ->
      List.map (fun a -> variant avoid (make_variable (fst (destruct_variable a) ^ "'", snd (destruct_variable a)))) m.avars) in
  let definitions = List.map2 (fun name m ->
      define environment an (Ident.to_string name)
        (make_abstractions (an.params @ m.avars, make_iterated_exists (rel_vars, make_conjunction (hyp_b, make_applications (m.rel, m.avars))))))
      names an.members in
  let consts = List.map snd definitions in
  let unfold j ts = unfold (fst (Internal_error.nth definitions j)) (an.params @ ts) in
  let inst_c j us = make_applications (Internal_error.nth consts j, us) in
  let hyp_a = consistent (fun m -> m.avars) in
  let coinducts = List.mapi (fun j m ->
      let w = exists_chain (right_side (conclusion (unfold j m.avars))) rel_vars (conj (assumption hyp_a) (assumption (inst_r j m.avars))) in
      let c_th = equality_modus_ponens (sym (unfold j m.avars)) w in
      generalise_list rel_vars (discharge hyp_a (generalise_list m.avars (discharge (inst_r j m.avars) c_th)))) an.members in
  let forth j m =
    choose_as rel_vars (equality_modus_ponens (unfold j m.avars) (assumption (inst_c j m.avars))) (fun hb ->
        let h, ra = conjunct_pair hb in
        let d_r = modus_ponens (specialise_list m.avars (Internal_error.nth (conj_parts count h) j)) ra in
        let subs = List.map (fun coinduct -> modus_ponens (specialise_list rel_vars coinduct) h) coinducts in
        modus_ponens (mono an.operators rels inst_r inst_c (fun k us -> specialise_list us (Internal_error.nth subs k)) (Internal_error.nth templates j)) d_r)
  in
  let forths = List.mapi (fun j m -> generalise_list m.avars (discharge (inst_c j m.avars) (forth j m))) an.members in
  let constant_cases = relation_cases an inst_c in
  let star k us = cases_at constant_cases k us in
  let step = list_conj (List.mapi (fun k m ->
      let strengthen = mono an.operators rels inst_c star (fun k' us -> specialise_list us (Internal_error.nth forths k')) (Internal_error.nth templates k) in
      generalise_list m.avars strengthen) an.members) in
  let stars = List.mapi (fun k m -> make_abstractions (m.avars, star k m.avars)) an.members in
  let cases = List.mapi (fun j m ->
      let c_as = inst_c j m.avars and d_as = star j m.avars in
      let co = beta_rule (specialise_list stars (Internal_error.nth coinducts j)) in
      let back = modus_ponens (specialise_list m.avars (modus_ponens co step)) (assumption d_as) in
      generalise_list m.avars (implication_antisymmetry_rule (discharge c_as (forth j m)) (discharge d_as back))) an.members in
  let prove_rule i cl =
    let prem_c = Option.map (subst_rel rels inst_c) cl.prem in
    let case = prove_case an constant_cases i (Option.map assumption prem_c) in
    let c_ts = equality_modus_ponens (sym (specialise_list cl.args (Internal_error.nth cases cl.target))) case in
    let premises_c = List.map (subst_rel rels inst_c) cl.premises in
    generalise_list cl.vars (match prem_c with Some pc -> curry premises_c (discharge pc c_ts) | None -> c_ts)
  in
  let rule_ths = List.mapi prove_rule an.clauses in
  let relation j _ =
    let rules = List.map (Internal_error.nth rule_ths) (own an j) in
    { kind = Coinductive; name = Internal_error.nth names j; const = Internal_error.nth consts j; params = an.params; rules;
      named_rules = []; rules_thm = list_conj rules; induct = Internal_error.nth coinducts j; strong_induct = None;
      cases = Internal_error.nth cases j }
  in
  { relations = List.mapi relation an.members; mutual_induct = joint rel_vars hyp_a coinducts }

(** Register a relation's rules with the classical reasoner.  Each rule is an
    introduction rule, and unsafe: which rule to use is a choice.  The cases
    theorem, read forwards, is what a membership gives; it is unsafe too,
    since for a recursive relation what it gives mentions the relation again,
    so taking it as safe would leave the safe steps with no end.

    A coinductive relation registers exactly the same rules.  Its clauses are
    still ones it is closed under, and its cases theorem is still the same
    biconditional; what differs is how it is proved, not how it is used. *)
let register environment d =
  Environment.add_rules environment Intro d.rules;
  Environment.add_rules environment Dest [ Logic.generalise_all (fst (equality_implication_rule (Logic.specialise_all d.cases))) ]

type closure = { closure_const : term; closure_rules : thm list; closure_induct : thm }

(* The lower-level entry points serve packages whose relations are internal
   to a construction, such as a datatype's trees and recursion graphs.  Their
   rules would only burden every later search, so they are not registered. *)
let new_inductive_closure environment name rules =
  Environment.transaction environment (fun () ->
      let analysis = analyse ~show:(show environment) ~operators:(operators environment) rules in
      match construct_closure environment [ name ] analysis with
      | [ closure_const ], [ closure_induct ], closure_rules -> { closure_const; closure_rules; closure_induct }
      | _ -> invalid_arg "inductive: one relation gives one constant")

let new_mutual_inductive_closure environment relations rules =
  Environment.transaction environment (fun () ->
      let names, variables = List.split relations in
      let analysis = analyse ~show:(show environment) ~operators:(operators environment) ~relations:variables rules in
      let consts, inducts, closure_rules = construct_closure environment names analysis in
      List.map2 (fun closure_const closure_induct -> { closure_const; closure_rules; closure_induct }) consts inducts)

(** The one relation of a group of one. *)
let single group = match group.relations with
  | [ relation ] -> relation
  | _ -> invalid_arg "inductive: one relation gives one constant"

let new_inductive_definition environment name rules =
  Environment.transaction environment (fun () ->
      single (construct_inductive ~strong:false environment [ name ] (analyse ~show:(show environment) ~operators:(operators environment) rules)))

let new_mutual_inductive_definition environment relations rules =
  Environment.transaction environment (fun () ->
      let names, variables = List.split relations in
      List.iter (fun v -> if not (is_variable v) then invalid_arg "inductive: a relation of a group is a variable") variables;
      if List.length (List.sort_uniq compare (List.map (fun v -> fst (destruct_variable v)) variables)) <> List.length variables then
        invalid_arg "inductive: the relations of a group are distinct";
      construct_inductive ~strong:false environment names
        (analyse ~show:(show environment) ~operators:(operators environment) ~relations:variables rules))

let new_coinductive_definition environment name rules =
  Environment.transaction environment (fun () ->
      single (construct_coinductive environment [ name ] (analyse ~show:(show environment) ~operators:(operators environment) rules)))

(** What the kernel would refuse when a constant is defined, refused first
    in the package's own terms: a name already declared, and a type variable
    of the rules that the constant's type, its parameters' types followed by
    the relation's, does not mention. Each relation of a group is defined
    over every rule, so each must mention every type variable of the
    rules. *)
let check_declarable environment (spec : Relation_spec.t) (relation : Relation_spec.relation) rules =
  let name = Ident.to_string relation.name in
  (if declares_constant (Environment.signature environment) name then
     Refusal.refuse ("inductive: constant " ^ name ^ " is already declared"));
  let declared = type_variables (List.fold_right (fun (_, ty) result -> make_function_type (ty, result)) spec.parameters relation.signature) in
  List.iter (fun variable ->
      if not (type_member variable declared) then
        Refusal.refuse ("inductive: the type variable " ^ destruct_type_variable variable ^ " occurs in the rules but not in the type of "
                  ^ name ^ " or of its parameters"))
    (term_type_variables rules)

let define environment (spec : Relation_spec.t) =
  Environment.transaction environment (fun () ->
      if List.is_empty spec.relations then invalid_arg "inductive: a group declares at least one relation";
      if List.is_empty spec.rules then Refusal.refuse "inductive: expected at least one rule";
      List.iteri (fun index (relation : Relation_spec.relation) ->
          if List.exists (fun (other : Relation_spec.relation) -> String.equal (Ident.to_string other.name) (Ident.to_string relation.name))
              (List.filteri (fun earlier _ -> earlier < index) spec.relations) then
            Refusal.refuse ("inductive: the relation " ^ Ident.to_string relation.name ^ " is declared more than once")) spec.relations;
      if List.length spec.context > List.length spec.parameters then
        Refusal.refuse "inductive: class context does not match the leading dictionary parameters";
      List.iteri (fun index class_ ->
          let registered = match Class_registry.find (Environment.classes environment) class_ with
            | Some registered -> registered
            | None -> Refusal.refuse ("inductive: unknown class " ^ Ident.to_string class_) in
          if not (Class_registry.is_dictionary registered (snd (Internal_error.nth spec.parameters index))) then
            Refusal.refuse "inductive: class context does not match the leading dictionary parameters") spec.context;
      let relations = List.map (fun (relation : Relation_spec.relation) ->
          make_variable (Ident.to_string relation.name, relation.signature)) spec.relations in
      let parameters = List.map make_variable spec.parameters in
      let rules = make_conjunctions (List.map (fun rule -> rule.Relation_spec.statement) spec.rules) in
      List.iter (fun relation -> check_declarable environment spec relation rules) spec.relations;
      let analysis = analyse ~show:(show environment) ~operators:(operators environment) ~parameters ~relations rules in
      (* The final anonymous proposition can itself be a conjunction of rules. *)
      let labels = List.map (fun rule -> rule.Relation_spec.label) spec.rules in
      let extra = List.length analysis.clauses - List.length labels in
      if extra > 0 && Option.is_some (List.hd (List.rev labels)) then
        Refusal.refuse "inductive: a named rule must conclude one relation application";
      let labels = Array.of_list (labels @ List.init extra (fun _ -> None)) in
      (* The bound relation variables are named apart from the constants: [r]
         for a relation alone, and after each relation in a group. *)
      let fresh = List.fold_left (fun fresh (relation : Relation_spec.relation) ->
          let name = match spec.relations with [ _ ] -> "r" | _ -> "r_" ^ Ident.basename relation.name in
          fresh @ [ variant (parameters @ fresh @ free_variables rules @ bound_vars rules) (make_variable (name, relation.signature)) ])
          [] spec.relations in
      let construct = match spec.kind with
        | Inductive -> construct_inductive ~strong:true environment
        | Coinductive -> construct_coinductive environment in
      let group = construct (List.map (fun (relation : Relation_spec.relation) -> relation.name) spec.relations)
          (rename_relations analysis fresh) in
      let group = {group with relations = List.mapi (fun j relation ->
          let named_rules = List.filter_map Fun.id (List.map2 (fun i theorem ->
              Option.map (fun label -> label, theorem) labels.(i))
              (own analysis j) relation.rules) in
          let principle = match spec.kind with Inductive -> "induct" | Coinductive -> "coinduct" in
          let reserved = [principle; "intros"; "cases"]
            @ (if Option.is_some relation.strong_induct then ["strong_induct"] else [])
            @ (if j = 0 && List.length group.relations > 1 then ["mutual_" ^ principle] else []) in
          ignore (List.fold_left (fun names (label, _) ->
              ignore (Ident.make [label]);
              if List.mem label names then
                Refusal.refuse ("inductive: rule name " ^ Ident.to_string relation.name ^ "." ^ label ^ " is already used");
              label :: names) reserved named_rules);
          {relation with named_rules}) group.relations} in
      List.iter (register environment) group.relations;
      (* Each constant takes its dictionaries as a constrained definition
         does, so it is recorded as one is, for the elaborator to supply
         them and the printer to suppress them. *)
      if spec.context <> [] then
        List.iter (fun (relation : Relation_spec.relation) ->
            Environment.register_dictionaries environment relation.name spec.context) spec.relations;
      group)

let rule_induction_tactic d : Tactics.tactic =
 fun g ->
  let vars, body = strip_forall g.Tactics.w in
  let ant, con = destruct_implication body in
  let predicate = match d.kind with Inductive -> con | Coinductive -> ant in
  let th = beta_rule (Logic.specialise_matching (make_abstractions (vars, predicate)) d.induct) in
  Tactics.admit "rule_induction_tactic" g th;
  let ant, con = destruct_implication (conclusion th) in
  if not (alpha_equal con g.Tactics.w) then Refusal.refuse "rule_induction_tactic: not the relation's induction";
  ([ { g with Tactics.w = ant } ], function [ s ] -> modus_ponens th s | _ -> Internal_error.violated "rule induction's justification expects one theorem")
