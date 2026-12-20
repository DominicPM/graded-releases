[@@@warning "+4"]

(** Reification of goal terms into a registered expression syntax. See the
    interface for the registration and the reading of terms. *)
open Kernel
open Syntax
open Conversion

let refuse fmt = Printf.ksprintf (fun message -> Refusal.refuse ("certify: " ^ message)) fmt

type t = {
  name : string;
  denotations : term list;
  meanings : (string * thm) list;
  empty : term option;
  extend : term option;
}

let meaning_role role = role = "meaning" || String.starts_with ~prefix:"meaning_" role

let reify_role role = role = "reify" || String.starts_with ~prefix:"reify_" role

let of_entry (entry : Reflection_registry.entry) =
  match List.filter_map (fun (role, term) -> if reify_role role then Some term else None) entry.terms with
  | [] -> None
  | denotations ->
      let name = Ident.to_string entry.name in
      let meanings = List.filter (fun (role, _) -> meaning_role role) entry.facts in
      let empty = List.assoc_opt "environment_empty" entry.terms
      and extend = List.assoc_opt "environment_extend" entry.terms in
      (match empty, extend with
       | Some _, None | None, Some _ ->
           refuse "the reification of %s names one of environment_empty and environment_extend without the other" name
       | Some _, Some _ | None, None -> ());
      Some {name; denotations; meanings; empty; extend}

let rec drop n list = if n <= 0 then list else match list with [] -> [] | _ :: rest -> drop (n - 1) rest

let rec take n list = if n <= 0 then [] else match list with [] -> [] | x :: rest -> x :: take (n - 1) rest

(** The registered denotation whose head is the constant [c]. *)
let registered r c =
  List.find_opt (fun denotation -> match fst (strip_applications denotation) with
      | Constant (d, _) -> symbol_equal c d
      | Variable _ | Application _ | Abstraction _ -> false) r.denotations

(** An application of one of the denotations, after the arguments it is
    registered with, such as a dictionary: that denotation as applied
    there, with those arguments, the expression and the environment;
    [None] for any other term. *)
let applied r s =
  match strip_applications s with
  | (Constant (c, _) as head), arguments ->
      Option.bind (registered r c) (fun denotation ->
          let n = List.length (snd (strip_applications denotation)) in
          match drop n arguments with
          | e :: environment when List.length arguments > n -> Some (make_applications (head, take n arguments), e, environment)
          | _ :: _ | [] -> None)
  | (Variable _ | Application _ | Abstraction _), _ -> None

let is_hole r ~variables s =
  match applied r s with
  | Some (_, (Variable _ as e), _) -> List.exists (alpha_equal e) variables
  | Some (_, (Constant _ | Application _ | Abstraction _), _) | None -> false

let holes r ~variables statement =
  let found = ref [] in
  let rec visit s =
    if is_hole r ~variables s then (if not (List.exists (alpha_equal s) !found) then found := s :: !found)
    else match s with
      | Application (f, x, _) -> visit f; visit x
      (* A term under a binder may mention the bound variable, which no
         match outside it can fix. *)
      | Abstraction _ | Variable _ | Constant _ -> () in
  visit statement;
  List.rev !found

let generalise r ~variables statement =
  let found = holes r ~variables statement in
  let avoid = ref (free_variables statement) in
  let pairs = List.map (fun s ->
      let fresh = variant !avoid (make_variable ("reified", type_of s)) in
      avoid := fresh :: !avoid;
      (fresh, s)) found in
  let rec replace s =
    match List.find_opt (fun (_, hole) -> alpha_equal hole s) pairs with
    | Some (fresh, _) -> fresh
    | None -> match s with
      | Application (f, x, _) ->
          let f' = replace f and x' = replace x in
          if f' == f && x' == x then s else make_application (f', x')
      | Abstraction _ | Variable _ | Constant _ -> s in
  (replace statement, pairs)

(** {1 Meanings at a hole's denotation} *)

type meaning = {
  theorem : thm;  (** [⊢ d (C x̄) ρ̄ = rhs] with its variables free. *)
  denotation : term;  (** [d], with the arguments it takes before the expression. *)
  environment : term list;  (** [ρ̄], distinct variables. *)
  rhs : term;
  expressions : (term * term) list;
      (** The arguments of [C] that are expressions, each with the
          denotation [rhs] applies to it. *)
  data : term list;  (** Its other arguments. *)
  atom : bool;  (** Whether [rhs] uses the environment outside denotations. *)
}

(** [x] and its denotation [d'] when [s] is [d' x ρ̄], for one of the
    denotations [d'], one of [parameters] [x] and the environment [ρ̄]. *)
let denoted r ~parameters ~environment s =
  match applied r s with
  | Some (denotation, (Variable _ as x), arguments)
    when List.exists (alpha_equal x) parameters && List.length arguments = List.length environment
         && List.for_all2 alpha_equal arguments environment -> Some (x, denotation)
  | Some (_, (Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None

(** [x] and its denotation when [s] is [d' x ρ̄] for an expression argument
    [x] of the meaning. *)
let hole_expression r (m : meaning) s =
  denoted r ~parameters:(List.map fst m.expressions) ~environment:m.environment s

let rec occurs_outside r m variable s =
  match hole_expression r m s with
  | Some _ -> false
  | None -> match s with
    | Variable _ -> alpha_equal s variable
    | Constant _ -> false
    | Application (f, x, _) -> occurs_outside r m variable f || occurs_outside r m variable x
    | Abstraction (_, body, _) -> occurs_outside r m variable body

(** The [parameters] that a right side applies a denotation to, with that
    denotation, in order of appearance. *)
let expression_parameters r ~parameters ~environment rhs =
  let found = ref [] in
  let rec visit s =
    match denoted r ~parameters ~environment s with
    | Some (x, d) -> if not (List.exists (fun (y, _) -> alpha_equal x y) !found) then found := (x, d) :: !found
    | None -> match s with
      | Application (f, x, _) -> visit f; visit x
      | Abstraction (_, body, _) -> visit body
      | Variable _ | Constant _ -> () in
  visit rhs;
  List.rev !found

(** The head of the left side of an equation. *)
let left_head theorem =
  match as_equation (conclusion theorem) with
  | Some (left, _) -> (match fst (strip_applications left) with
      | Constant (c, _) -> Some c
      | Variable _ | Application _ | Abstraction _ -> None)
  | None -> None

(** The meanings instantiated at the denotation [denotation] of a hole, as
    its claim rule's match has typed it, with [arity] environment
    arguments: the registered meanings of that denotation, or its own
    equations where none is registered. *)
let meanings_at r (environment : Computation.environment) ~avoid ~denotation ~arity =
  let head, prefix = strip_applications denotation in
  let symbol = match head with
    | Constant (symbol, _) -> symbol
    | Variable _ | Application _ | Abstraction _ -> refuse "a denotation of %s is not a constant" r.name in
  let split (role, theorem) =
    List.map (fun th -> (role, th)) (Logic.conjuncts (snd (Logic.specialise_all_variables avoid theorem))) in
  let meanings = List.concat_map split r.meanings in
  List.iter (fun (role, theorem) ->
      match left_head theorem with
      | Some c when Option.is_some (registered r c) -> ()
      | Some _ | None ->
          refuse "the meaning %s of %s is not an equation [∀x̄. ⟦C x̄⟧ ρ = r] of one of its denotations" role r.name)
    meanings;
  let declared = match List.filter (fun (_, theorem) -> match left_head theorem with
      | Some c -> symbol_equal c symbol
      | None -> false) meanings with
    | _ :: _ as declared -> declared
    | [] ->
        match environment.definitions (symbol.name ^ ".simps") with
        | [] -> refuse "the reification of %s names no meaning of %s, which has no equations of its own" r.name symbol.name
        | equations -> List.concat_map (fun th -> split (symbol.name ^ ".simps", th)) equations in
  List.map (fun (role, theorem) ->
      let malformed () = refuse "the meaning %s of %s is not an equation [∀x̄. ⟦C x̄⟧ ρ = r] of its denotation" role r.name in
      let theorem = snd (Logic.specialise_all_variables avoid theorem) in
      let left, _ = match as_equation (conclusion theorem) with Some shape -> shape | None -> malformed () in
      let head, arguments = strip_applications left in
      let n = List.length prefix in
      if List.length arguments <> n + 1 + arity then
        refuse "the meaning %s of %s does not apply the denotation to an expression and %d environment arguments" role r.name arity;
      let instance = make_applications (head, take n arguments) in
      let theorem = match Matching.first_order [] instance denotation with
        | substitution -> instantiate_substitution substitution theorem
        | exception Matching.Match_miss _ -> refuse "the meaning %s of %s is not about the denotation the claim applies" role r.name in
      let left, rhs = destruct_equation (conclusion theorem) in
      let _, arguments = strip_applications left in
      match drop n arguments with
      | expression :: environment ->
          if not (List.for_all is_variable environment) then malformed ();
          let parameters = free_variables expression in
          let expressions = expression_parameters r ~parameters ~environment rhs in
          let data = List.filter (fun v -> not (List.exists (fun (x, _) -> alpha_equal x v) expressions)) parameters in
          let m = { theorem; denotation; environment; rhs; expressions; data; atom = false } in
          { m with atom = List.exists (fun v -> occurs_outside r m v rhs) environment }
      | [] -> malformed ()) declared

(** {1 Reading a term} *)

exception Miss

type atom_source =
  | Matched of meaning * thm
      (** The atom meaning and its instance at the given environment,
          [⊢ ⟦V i⟧ ρ = a]. *)
  | Indexed of meaning * int  (** The atom meaning and the atom's position in its environment. *)

type node =
  | Node of meaning * (term * term) list * (term * node) list * term
      (** A meaning, the values of its data and the readings of its
          expressions, and the term read. *)
  | Literal of meaning * term * thm
      (** A meaning of one data argument at a value, and [⊢ r = t] for its
          right side [r] there and the literal [t]. *)
  | Unfolded of thm * node
      (** [⊢ t = t'] by a definition of the head of [t], and the reading of
          [t']. *)
  | Atom of term * atom_source

(** The data values and the subterms for the expressions with which the
    right side of a meaning that does not use the environment is [t]. *)
let skeleton r m t =
  let data = ref [] and parts = ref [] in
  let rec go p t =
    match hole_expression r m p with
    | Some (x, _) ->
        (match List.find_opt (fun (y, _) -> alpha_equal x y) !parts with
         | Some (_, t') -> if not (alpha_equal t t') then raise Miss
         | None -> parts := (x, t) :: !parts)
    | None ->
        match p with
        | Variable _ when List.exists (alpha_equal p) m.data ->
            (match List.find_opt (fun (v, _) -> alpha_equal v p) !data with
             | Some (_, t') -> if not (alpha_equal t t') then raise Miss
             | None ->
                 (* Data is what a checker computes on: a closed value. *)
                 if not (type_equal (type_of p) (type_of t)) || free_variables t <> [] then raise Miss;
                 data := (p, t) :: !data)
        | Application (f, a, _) ->
            (match t with
             | Application (g, b, _) -> go f g; go a b
             | Variable _ | Constant _ | Abstraction _ -> raise Miss)
        | Variable _ | Constant _ | Abstraction _ -> if not (alpha_equal p t) then raise Miss in
  go m.rhs t;
  (List.rev !data, List.rev !parts)

(** The state of one reification: the computation that evaluates literals
    and atoms, the meanings at each denotation met, and the atoms of an
    environment it builds. *)
type state = {
  environment : Computation.environment;
  plain : Computation.evaluator Lazy.t;
  meanings : term -> meaning list;  (** The meanings at a denotation as applied. *)
  mutable atoms : term list;  (** Newest first. *)
}

let numerals st = match Computation.numerals (Lazy.force st.plain) with
  | Some numerals -> numerals
  | None -> refuse "reification needs the binary numerals of the prelude"

(** [⊢ r = t] for the right side [r] of a meaning of one data argument [c]
    at the literal of [t]'s value at [c]'s type, where [r] there computes to
    that value. *)
let literal st meanings t =
  if free_variables t <> [] then None
  else if not (Evaluation.numeral_literal (numerals st) t || Evaluation.numeral_operation (numerals st) t) then None else
  let evaluator = Lazy.force st.plain in
  match Computation.evaluate ~allow_unchanged:true evaluator t with
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
  | valued ->
      let value = right_side (conclusion valued) in
      match Evaluation.numeral_decimal (numerals st) value with
      | None -> None
      | Some decimal ->
          List.find_map (fun m ->
              match m.data, m.expressions with
              | [ c ], [] when not m.atom ->
                  (match Evaluation.numeral_term (numerals st) (type_of c) decimal with
                   | None -> None
                   | Some argument ->
                       let right = substitute [ (argument, to_variable c) ] m.rhs in
                       match Computation.evaluate ~allow_unchanged:true evaluator right with
                       | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
                       | computed when alpha_equal (right_side (conclusion computed)) value ->
                           Some (Literal (m, argument, transitivity computed (sym valued)))
                       | _ -> None)
              | _ -> None) meanings

(** [⊢ t = t'] with [t'] beta-normal, where the head of [t] is a constant
    with a visible definition [c x̄ = b] that [t] applies to all its
    arguments. *)
let unfolding st t =
  match strip_applications t with
  | Constant ({ name; _ }, _), arguments ->
      List.find_map (fun definition ->
          let _, definition = Logic.specialise_all_variables (free_variables t) definition in
          match as_equation (conclusion definition) with
          | None -> None
          | Some (left, _) ->
              let extra = List.length arguments - List.length (snd (strip_applications left)) in
              if extra < 0 then None
              else
                let rec strip k t = if k = 0 then t else match t with
                    | Application (f, _, _) -> strip (k - 1) f
                    | Variable _ | Constant _ | Abstraction _ -> t in
                match Matching.first_order [] left (strip extra t) with
                | exception Matching.Match_miss _ -> None
                | substitution ->
                    let instance = instantiate_substitution substitution definition in
                    let applied = List.fold_left apply_to_theorem instance (drop (List.length arguments - extra) arguments) in
                    if not (alpha_equal (left_side (conclusion applied)) t) then None
                    else Some (transitivity applied (beta_normalise_conversion (right_side (conclusion applied)))))
        (st.environment.visible_definitions (name ^ ".def"))
  | (Variable _ | Application _ | Abstraction _), _ -> None

(** The atoms of an environment written by [environment_extend], in
    order; [None] for another term. *)
let elements r environment =
  match r.empty, r.extend with
  | Some empty, Some extend ->
      let rec go t acc =
        if alpha_equal t empty then Some (List.rev acc)
        else match strip_applications t with
          | head, [ a; rest ] when alpha_equal head extend -> go rest (a :: acc)
          | _ -> None in
      go environment []
  | _ -> None

(** Where each hole's environment comes from. *)
type source = Given of term list | Built

(* A term no meaning reads, neither as it stands nor as a literal, is read
   through the definition of its head where it has one, unless that reads
   it as nothing but an atom; the atoms of the definition's reading are
   numbered only when it is kept. *)
let rec read r st ~denotation ~source t =
  let meanings = st.meanings denotation in
  let structural = List.find_map (fun m ->
      if m.atom then None
      else match skeleton r m t with
        | exception Miss -> None
        | data, parts ->
            Some (Node (m, data, List.map (fun (x, part) ->
                (x, read r st ~denotation:(List.assoc x m.expressions) ~source part)) parts, t)))
      meanings in
  match structural with
  | Some node -> node
  | None ->
      match literal st meanings t with
      | Some node -> node
      | None ->
          let unfolded = match unfolding st t with
            | None -> None
            | Some th ->
                let atoms = st.atoms in
                match read r st ~denotation ~source (right_side (conclusion th)) with
                | Atom _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> st.atoms <- atoms; None
                | (Node _ | Literal _ | Unfolded _) as node -> Some (Unfolded (th, node)) in
          match unfolded with
          | Some node -> node
          | None -> Atom (t, atom r st meanings ~source t)

and atom r st meanings ~source t =
  let atomic = match List.filter (fun m -> m.atom) meanings with
    | [ m ] -> m
    | [] -> refuse "%s is not in the expression syntax of %s, which has no meaning for atoms"
              (st.environment.algebra.show t) r.name
    | _ :: _ :: _ -> refuse "the reification of %s has more than one meaning that uses the environment" r.name in
  let shown () = st.environment.algebra.show t in
  match source with
  | Built ->
      let rec index i = function
        | [] -> st.atoms <- t :: st.atoms; List.length st.atoms - 1
        | a :: rest -> if alpha_equal a t then i else index (i + 1) rest in
      Indexed (atomic, index 0 (List.rev st.atoms))
  | Given environment ->
      let instance = instantiate_theorem (List.map2 (fun value v -> (value, to_variable v)) environment atomic.environment)
          atomic.theorem in
      let _, rhs = destruct_equation (conclusion instance) in
      let given = { atomic with theorem = instance; rhs; environment = [] } in
      match skeleton r given t with
      | data, [] -> Matched (atomic, instantiate_theorem (List.map (fun (v, value) -> (value, to_variable v)) data) instance)
      | _ :: _, _ :: _ | [], _ :: _ -> refuse "the atom meaning of %s reads an expression" r.name
      | exception Miss ->
          match environment with
          | [ written ] ->
              (match elements r written with
               | Some atoms ->
                   (match List.find_index (alpha_equal t) atoms with
                    | Some i -> Indexed (atomic, i)
                    | None -> refuse "%s is not an atom of the environment the goal gives" (shown ()))
               | None -> refuse "%s is not in the environment the goal gives" (shown ()))
          | _ -> refuse "%s is not in the environment the goal gives" (shown ())

(** {1 Proving the reading} *)

(** [⊢ s = t] for the instance [s] of a right side [p] whose expressions'
    denotations are proved equal to their parts of [t] by [proofs]; [None]
    where [s] is [t]. *)
let rec along r m proofs p s t =
  match hole_expression r m p with
  | Some (x, _) -> Some (snd (List.find (fun (y, _) -> alpha_equal x y) proofs))
  | None ->
      match p, s, t with
      | Application (f, a, _), Application (fs, as_, _), Application (ft, at, _) ->
          (match along r m proofs f fs ft, along r m proofs a as_ at with
           | None, None -> None
           | Some pf, None -> Some (apply_to_theorem pf as_)
           | None, Some pa -> Some (apply_to_term fs pa)
           | Some pf, Some pa -> Some (application_congruence pf pa))
      | (Variable _ | Constant _ | Application _ | Abstraction _), _, _ -> None

let chain th = function None -> th | Some step -> transitivity th step

(** The expression of a node and [⊢ d e ρ̄ = t], with [environment] the
    values of the environment arguments, [index] the literal of an atom's
    position and [lookup] the computation of an atom meaning's right side. *)
let rec prove r ~environment ~index ~lookup node =
  let bind (m : meaning) = List.map2 (fun value v -> (value, to_variable v)) environment m.environment in
  let expression_of (m : meaning) th =
    let left, _ = destruct_equation (conclusion th) in
    let _, prefix = strip_applications m.denotation in
    match drop (List.length prefix) (snd (strip_applications left)) with
    | e :: _ -> e
    | [] -> refuse "a meaning's instance lost its expression" in
  let checked th target =
    if not (alpha_equal (right_side (conclusion th)) target) then
      refuse "the denotation of the expression read is not the term it was read from";
    th in
  match node with
  | Node (m, data, parts, target) ->
      let built = List.map (fun (x, part) -> (x, prove r ~environment ~index ~lookup part)) parts in
      let theta = List.map (fun (v, value) -> (value, to_variable v)) data
                  @ List.map (fun (x, (e, _)) -> (e, to_variable x)) built @ bind m in
      let instance = instantiate_theorem theta m.theorem in
      let proofs = List.map (fun (x, (_, th)) -> (x, th)) built in
      let step = along r m proofs m.rhs (right_side (conclusion instance)) target in
      let th = checked (chain instance step) target in
      (expression_of m th, th)
  | Literal (m, argument, computed) ->
      let c = match m.data with [ c ] -> c | _ -> refuse "a literal meaning has more than one argument" in
      let instance = instantiate_theorem ((argument, to_variable c) :: bind m) m.theorem in
      let th = transitivity instance computed in
      (expression_of m th, th)
  | Unfolded (definition, node) ->
      let e, th = prove r ~environment ~index ~lookup node in
      (e, transitivity th (sym definition))
  | Atom (_, Matched (m, th)) -> (expression_of m th, th)
  | Atom (target, Indexed (m, i)) ->
      let v = match m.data with [ v ] -> v | _ -> refuse "the atom meaning must have one argument, the atom's index" in
      if not (type_equal (type_of v) nat_type) then refuse "the atom meaning's index must be a natural number";
      let instance = instantiate_theorem ((index i, to_variable v) :: bind m) m.theorem in
      let th = checked (transitivity instance (lookup (right_side (conclusion instance)))) target in
      (expression_of m th, th)

(** {1 Solving a claim} *)

let solve r environment (goal : Tactics.goal) ~variables statement target =
  let generalised, pairs = generalise r ~variables statement in
  match Matching.first_order [] generalised target with
  | exception Matching.Match_miss _ -> None
  | _, _ :: _ -> None
  | terms, [] ->
      let bound v = List.find_map (fun (term, var) -> if alpha_equal (var_term var) v then Some term else None) terms in
      let values = List.filter_map (fun v -> Option.map (fun value -> (value, to_variable v)) (bound v)) variables in
      let frame = Tactics.mk_goal ~bound:goal.bound truth_term in
      let avoid = free_variables target @ free_variables statement @ goal.ctx in
      (* The meanings at each denotation as applied, with each number of
         environment arguments, found once. *)
      let found = ref [] in
      let meanings_with ~arity denotation =
        match List.find_opt (fun ((d, n), _) -> n = arity && alpha_equal d denotation) !found with
        | Some (_, meanings) -> meanings
        | None ->
            let meanings = meanings_at r environment ~avoid ~denotation ~arity in
            found := ((denotation, arity), meanings) :: !found;
            meanings in
      let plain = lazy (Computation.evaluator environment frame []) in
      let built = ref None in
      let atoms = ref [] in
      (* Each hole: its expression variable, where its environment comes
         from, and the reading of its term. The atoms an environment is
         built from are shared by every hole. *)
      let readings = List.map (fun (fresh, hole) ->
          let t = match bound fresh with Some t -> t | None -> refuse "a reified term was not matched" in
          let applied_denotation, e, arguments = match applied r hole with
            | Some reading -> reading
            | None -> refuse "a hole applies no expression" in
          let denotation = substitute values applied_denotation in
          let source =
            if List.for_all (fun a -> List.for_all (fun v -> Option.is_some (bound v)) (free_variables a)) arguments
            then Given (List.map (substitute values) arguments)
            else match arguments with
              | [ Variable _ as v ] when List.exists (alpha_equal v) variables ->
                  (match !built with
                   | Some w when not (alpha_equal w v) -> refuse "reified terms of %s with different environments to build" r.name
                   | Some _ | None -> built := Some v);
                  if Option.is_none r.empty then
                    refuse "the claim leaves the environment of %s open, and %s names no environment_empty and environment_extend to build it" r.name r.name;
                  Built
              | [] | (Variable _ | Constant _ | Application _ | Abstraction _) :: _ ->
                  refuse "the environment of a reified term must be fixed by the claim's match or be one of its variables" in
          let st = { environment; plain; meanings = meanings_with ~arity:(List.length arguments); atoms = !atoms } in
          let node = read r st ~denotation ~source t in
          atoms := st.atoms;
          (e, source, node)) pairs in
      let atoms = List.rev !atoms in
      let constructed = match r.empty, r.extend, !built with
        | Some empty, Some extend, Some v ->
            (* A constructor of a polymorphic type, as Nil and Cons of lists
               are, is registered at a type variable unless annotated, and
               the environment it builds is then of no type the claim takes. *)
            let show = environment.algebra.show_type in
            let typed role term wanted =
              if not (type_equal (type_of term) wanted) then
                refuse "the %s of %s has type %s, not %s, the type of the environment its claim builds%s" role r.name
                  (show (type_of term)) (show wanted)
                  (if Kernel.type_variables (type_of term) <> [] then
                     "; it is polymorphic, so register it with a type annotation, as (Nil : list ℝ) or (Cons : ℝ → list ℝ → list ℝ)"
                   else "") in
            let environment_type = type_of v in
            typed "environment_empty" empty environment_type;
            List.iter (fun a ->
                typed "environment_extend" extend
                  (make_function_type (type_of a, make_function_type (environment_type, environment_type)))) (take 1 atoms);
            List.fold_right (fun a rest -> make_applications (extend, [ a; rest ])) atoms empty
        | _ -> truth_term in
      let numerals () = match Computation.numerals (Lazy.force plain) with
        | Some numerals -> numerals
        | None -> refuse "reification needs the binary numerals of the prelude" in
      let index i = Evaluation.natural_machine_term (numerals ()) i in
      let lookup_with cutpoints =
        let evaluator = lazy (Computation.evaluator ~opaque:cutpoints environment frame []) in
        fun t -> Computation.evaluate ~allow_unchanged:true (Lazy.force evaluator) t in
      let proved = List.map (fun (e, source, node) ->
          let environment_values, cutpoints = match source with
            | Given values -> values, List.concat_map (fun value -> Option.value ~default:[] (elements r value)) values
            | Built -> [ constructed ], atoms in
          let expression, th = prove r ~environment:environment_values ~index ~lookup:(lookup_with cutpoints) node in
          (e, expression, th)) readings in
      let values = values
                   @ List.map (fun (e, expression, _) -> (expression, to_variable e)) proved
                   @ (match !built with Some v -> [ (constructed, to_variable v) ] | None -> []) in
      let fixed v = List.exists (fun (_, x) -> alpha_equal (var_term x) v) values in
      if not (List.for_all fixed variables) then None
      else
        let instance = substitute values statement in
        let equations = List.map (fun (_, _, th) -> th) proved in
        let rec walk s g =
          (* Two terms may read as one expression, so an equation is
             chosen by both of its sides. *)
          match List.find_opt (fun th -> alpha_equal (left_side (conclusion th)) s
                                         && alpha_equal (right_side (conclusion th)) g) equations with
          | Some th -> Some th
          | None ->
              if alpha_equal s g then None
              else match s, g with
                | Application (f, a, _), Application (f', a', _) ->
                    (match walk f f', walk a a' with
                     | None, None -> None
                     | Some pf, None -> Some (apply_to_theorem pf a)
                     | None, Some pa -> Some (apply_to_term f pa)
                     | Some pf, Some pa -> Some (application_congruence pf pa))
                | Abstraction (v, b, _), Abstraction (v', b', _) when alpha_equal (var_term v) (var_term v') ->
                    Option.map (abstraction_congruence (var_term v)) (walk b b')
                | (Variable _ | Constant _ | Application _ | Abstraction _), _ ->
                    refuse "the claim's instance differs from the goal outside the reified terms" in
        let bridge = match walk instance target with Some th -> th | None -> reflexive instance in
        if not (alpha_equal (right_side (conclusion bridge)) target) then
          refuse "the claim's instance is not the goal once its terms are reified";
        Some (values, bridge)
