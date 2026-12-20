[@@@warning "+4"]

(** The vocabulary of a registered separation logic; see the interface. *)

open Kernel

let handler = "separation_entailment"

(* {1 Registrations} *)

type t = {
  name : Ident.t;
  parameters : term list;
  condition : term;
  entails : term;
  star : term;
  emp : term;
  pure : term option;
  exists : term option;
  true_ : term option;
  wand : term option;
  forall : term option;
  and_ : term option;
  later : term option;
  closed : term option;
  persistent : term option;
  facts : (string * thm) list;
}

let decode (registration : Derivation_registry.registration) =
  let opened = Derivation_registry.opened registration in
  let term role = List.assoc_opt role opened.opened_terms in
  let required role = match term role with
    | Some term -> term
    | None -> invalid_arg ("Sep_vocabulary.decode: the registration binds no " ^ role) in
  { name = registration.name; parameters = opened.parameters; condition = opened.condition;
    entails = required "entails"; star = required "star"; emp = required "emp"; pure = term "pure";
    exists = term "exists"; true_ = term "true"; wand = term "wand"; forall = term "forall"; and_ = term "and";
    later = term "later"; closed = term "closed";
    persistent = term "persistent";
    facts = opened.opened_facts }

let registrations (syntax : Syntax_context.t) =
  List.filter_map (fun (registration : Derivation_registry.registration) ->
      if registration.handler = handler then Some (decode registration) else None)
    (Derivation_registry.registrations syntax.derivations)

(* {1 Instances} *)

type instance = {
  vocabulary : t;
  arguments : term list;
  types : (simple_type * type_variable) list;
  condition_at : term;
  entails_at : term;
  star_at : term;
  emp_at : term;
  pure_at : term option;
  exists_at : term option;
  true_at : term option;
  wand_at : term option;
  forall_at : term option;
  and_at : term option;
  later_at : term option;
  closed_at : term option;
  persistent_at : term option;
}

(* A substitution as matching builds it. *)
type substitution = (term * var) list * (simple_type * type_variable) list

let apply_substitution ((terms, types) : substitution) term = substitute terms (instantiate types term)

(* The matcher keys its term assignments by the type-instantiated variable. *)
let unassigned parameters ((terms, types) : substitution) =
  List.filter_map (fun parameter ->
      let at = instantiate types parameter in
      if List.exists (fun (_, var) -> alpha_equal (var_term var) at) terms then None else Some at) parameters

(* Extend a substitution of the parameters so that [pattern], a term of the
   vocabulary, becomes [target]. *)
let extend ~parameters (substitution : substitution) pattern target =
  let pattern = apply_substitution substitution pattern in
  let open_parameters = unassigned parameters substitution in
  let fixed = List.filter (fun variable -> not (Syntax.term_member variable open_parameters)) (free_variables pattern) in
  match Matching.first_order fixed pattern target with
  | exception (Matching.Match_miss _ | Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
  | terms, types ->
      let open_parameters = List.map (instantiate types) open_parameters in
      let terms = List.filter (fun (_, var) -> Syntax.term_member (var_term var) open_parameters) terms in
      Some (fst substitution @ terms,
            List.fold_left (fun types (ty, (tyvar : type_variable)) ->
                if List.exists (fun (_, (other : type_variable)) -> type_equal (other :> simple_type) (tyvar :> simple_type)) types then types
                else (ty, tyvar) :: types)
              (snd substitution) types)

let determined ~parameters (substitution : substitution) =
  unassigned parameters substitution = []

(* The subterms of a term, each with the applications it heads stripped of
   up to [arity] arguments: the candidates a role term of that arity meets. *)
let heads terms =
  let found = ref [] in
  Term_nodes.visit (fun node ->
      found := node :: !found;
      (match Syntax.strip_applications node with
       | _, [] -> ()
       | _, _ :: _ -> found := Syntax.operator node :: !found)) terms;
  !found

let instance_of (vocabulary : t) ~assumptions goal =
  let parameters = vocabulary.parameters in
  match Syntax.strip_applications goal with
  | relation, [_; _] -> (
      match extend ~parameters ([], []) vocabulary.entails relation with
      | None -> Error "no registration's entailment states the goal"
      | Some substitution ->
          let role_terms = List.filter (fun term -> not (Syntax.term_member term parameters))
              (List.filter_map Fun.id [Some vocabulary.star; Some vocabulary.emp; vocabulary.pure; vocabulary.exists;
                                       vocabulary.true_; vocabulary.wand;
                                       vocabulary.forall; vocabulary.and_; vocabulary.later;
                                       vocabulary.closed; vocabulary.persistent]) in
          let candidates = heads [goal] in
          let substitution = List.fold_left (fun substitution term ->
              if determined ~parameters substitution then substitution
              else match List.find_map (extend ~parameters substitution term) candidates with
                | Some extended -> extended
                | None -> substitution) substitution role_terms in
          let partial = substitution in
          (* The condition is stated by one assumption, or, as the locale
             assumptions of a locale extending another, conjunct by
             conjunct. *)
          let by_conjunct substitution conjunct =
            if determined ~parameters substitution then substitution
            else Option.value (List.find_map (extend ~parameters substitution conjunct) assumptions) ~default:substitution in
          let substitution =
            if determined ~parameters substitution then Some substitution
            else match List.find_map (extend ~parameters substitution vocabulary.condition) assumptions with
              | Some substitution -> Some substitution
              | None -> Some (List.fold_left by_conjunct substitution (Syntax.strip_conjunctions vocabulary.condition)) in
          match substitution with
          | Some substitution when determined ~parameters substitution ->
              let at = apply_substitution substitution in
              let arguments = List.map at parameters in
              Ok { vocabulary; arguments; types = snd substitution; condition_at = at vocabulary.condition;
                   entails_at = at vocabulary.entails; star_at = at vocabulary.star; emp_at = at vocabulary.emp;
                   pure_at = Option.map at vocabulary.pure; exists_at = Option.map at vocabulary.exists;
                   true_at = Option.map at vocabulary.true_; wand_at = Option.map at vocabulary.wand;
                   forall_at = Option.map at vocabulary.forall; and_at = Option.map at vocabulary.and_;
                   later_at = Option.map at vocabulary.later; closed_at = Option.map at vocabulary.closed;
                   persistent_at = Option.map at vocabulary.persistent }
          | (Some _ | None) as reached ->
              let substitution = Option.value reached ~default:partial in
              let open_ = unassigned parameters substitution in
              Error (Printf.sprintf "the goal and its assumptions do not determine the parameter %s of %s"
                       (String.concat ", " (List.map (fun v -> fst (Syntax.destruct_variable v)) open_))
                       (Ident.to_string vocabulary.name)))
  | _ -> Error "the goal is no entailment"

(* How much of the logic a registration supplies: its optional operators
   and its laws. A locale's registration is visible in the locales that
   extend it, beside their own richer ones. *)
let breadth instance =
  List.length (List.filter Option.is_some
                 [instance.pure_at; instance.exists_at; instance.true_at; instance.wand_at; instance.forall_at;
                  instance.and_at; instance.later_at; instance.closed_at; instance.persistent_at])
  + List.length instance.vocabulary.facts

let find ~assumptions syntax goal =
  match registrations syntax with
  | [] -> Error ("no " ^ handler ^ " registration is visible; import the theory that registers one")
  | registrations ->
      let results = List.map (fun vocabulary -> instance_of vocabulary ~assumptions goal) registrations in
      (* Of the registrations that fit, the broadest; the first of equals. *)
      let broadest best = function
        | Ok instance -> (match best with
            | Some chosen when breadth chosen >= breadth instance -> best
            | Some _ | None -> Some instance)
        | Error _ -> best in
      match List.fold_left broadest None results with
      | Some instance -> Ok instance
      | None ->
          (* The most telling reason: one that got past the entailment. *)
          let reasons = List.filter_map (function Error reason -> Some reason | Ok _ -> None) results in
          Error (match List.find_opt (fun reason -> reason <> "no registration's entailment states the goal") reasons with
                 | Some reason -> reason
                 | None -> List.hd reasons)

let law instance ~condition role =
  match List.assoc_opt role instance.vocabulary.facts with
  | None -> None
  | Some fact ->
      if not (Derivation_registry.conditional ~parameters:instance.vocabulary.parameters
                ~condition:instance.vocabulary.condition) then Some fact
      else
        let fact = instantiate_type_variables instance.types fact in
        Some (Logic.modus_ponens (Logic.specialise_list instance.arguments fact) condition)

(* The two arguments of a binary application of a term matching [operator]:
   the role terms may be applied to the parameters already, so the operator
   is everything but the last two arguments. *)
let binary (vocabulary : t) operator term =
  match Syntax.strip_applications term with
  | _, ([] | [_]) -> None
  | _, _ :: _ :: _ ->
      let left = Syntax.operand (Syntax.operator term) and right = Syntax.operand term in
      if Option.is_some (extend ~parameters:vocabulary.parameters ([], []) operator
                           (Syntax.operator (Syntax.operator term)))
      then Some (left, right) else None

let entailment (vocabulary : t) term = binary vocabulary vocabulary.entails term

let rec factors (vocabulary : t) term =
  match binary vocabulary vocabulary.star term with
  | Some (left, right) -> factors vocabulary left @ factors vocabulary right
  | None -> [term]
