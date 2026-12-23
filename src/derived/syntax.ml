(** Derived syntax functions: constructors and destructors for the
    connectives, quantifiers and natural numbers.  Nothing here is trusted.
    The logic's own constants are recognised by their identities in the
    initial signature, which every signature extends, never by name. *)

[@@@warning "+4"]

open Kernel

let destruct_type = function
  | Type_application (s, args, _) -> (s.name, args)
  | Type_variable _ -> Refusal.refuse "destruct_type: the type is a type variable"

let destruct_type_variable = function
  | Type_variable s -> s
  | Type_application _ -> Refusal.refuse "destruct_type_variable: the type is not a type variable"

let is_type_application = function Type_application _ -> true | Type_variable _ -> false

let is_constant = function Constant _ -> true | Variable _ | Application _ | Abstraction _ -> false

let is_abstraction = function Abstraction _ -> true | Variable _ | Constant _ | Application _ -> false

let is_application = function Application _ -> true | Variable _ | Constant _ | Abstraction _ -> false

let destruct_variable = function Variable { var_name = s; var_ty = ty; _ } -> (s, ty) | Constant _ | Application _ | Abstraction _ -> Refusal.refuse "destruct_variable: the term is not a variable"

let destruct_constant = function Constant (s, ty) -> (s.name, ty) | Variable _ | Application _ | Abstraction _ -> Refusal.refuse "destruct_constant: the term is not a constant"

let destruct_application = function
  | Application (f, x, _) -> (f, x)
  | Variable _ | Constant _ | Abstraction _ -> Refusal.refuse "destruct_application: the term is not an application"

let destruct_abstraction = function
  | Abstraction (v, b, _) -> (var_term v, b)
  | Variable _ | Constant _ | Application _ -> Refusal.refuse "destruct_abstraction: the term is not an abstraction"

let operator = function Application (l, _, _) -> l | Variable _ | Constant _ | Abstraction _ -> Refusal.refuse "operator: the term is not an application"

let operand = function Application (_, r, _) -> r | Variable _ | Constant _ | Abstraction _ -> Refusal.refuse "operand: the term is not an application"

let function_symbol = type_symbol Signature.initial "fun"

let make_function_type (ty1, ty2) = apply_type function_symbol [ty1; ty2]

let destruct_function_type ty =
  match ty with
  | Type_application (s, [ a; b ], _) when symbol_equal s function_symbol -> (a, b)
  | Type_variable _ | Type_application _ -> Refusal.refuse "destruct_function_type: the type is not a function type"

let nat_type = make_type Signature.initial ("nat", [])

let rec type_match vty cty (sofar : (simple_type * type_variable) list) =
  match (vty, cty) with
  | Type_variable _, _ -> (
      match List.find_opt (fun (_, v) -> type_equal (v : type_variable :> simple_type) vty) sofar with
      | Some (t, _) -> if type_equal t cty then sofar
          else Refusal.refuse "type matching: a type variable would stand for two different types"
      | None -> (cty, to_type_variable vty) :: sofar)
  | Type_application (c, args, _), Type_application (c', args', _)
    when symbol_equal c c' && List.length args = List.length args' ->
      List.fold_left2 (fun acc a b -> type_match a b acc) sofar args args'
  | (Type_application _), _ -> Refusal.refuse "type matching: the types are built from different type constructors"

let at_type term ty =
  let term = instantiate (type_match (type_of term) ty []) term in
  if not (type_equal (type_of term) ty) then Refusal.refuse "type instance: the requested type is not an instance of the term's type";
  term

let make_applications (h, t) = List.fold_left (fun f x -> make_application (f, x)) h t

let make_abstractions (vs, bod) = List.fold_right (fun v b -> make_abstraction (v, b)) vs bod

let strip_applications tm =
  let rec go tm acc = match tm with Application (f, x, _) -> go f (x :: acc) | Variable _ | Constant _ | Abstraction _ -> (tm, acc) in
  go tm []

let bound_variable tm = fst (destruct_abstraction tm)

let body tm = snd (destruct_abstraction tm)

(** The identity of one of the logic's constants. *)
let logical name = constant_symbol Signature.initial name

let eq_symbol = logical "="

(** Theorems are compared by what they say — conclusion, hypotheses,
    context and grade, alpha-invariantly — and never through the evidence
    they carry. *)
let compare_thm a b =
  match alpha_compare (conclusion a) (conclusion b) with
  | 0 -> (
      match List.compare alpha_compare (hypotheses a) (hypotheses b) with
      | 0 -> (
          match List.compare alpha_compare (context a) (context b) with
          | 0 -> World.compare (grade a) (grade b)
          | c -> c)
      | c -> c)
  | c -> c

let make_equation (l, r) = make_application (make_application (constant_at eq_symbol (type_of l), l), r)

let is_equation tm = match tm with Application (Application (Constant (s, _), _, _), _, _) -> symbol_equal s eq_symbol | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let destruct_equation = function
  | Application (Application (Constant (s, _), l, _), r, _) when symbol_equal s eq_symbol -> (l, r)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> Refusal.refuse "destruct_equation: the term is not an equation"

let left_side tm = fst (destruct_equation tm)

let right_side tm = snd (destruct_equation tm)

let truth_term = make_constant Signature.initial ("T", [])

let falsity_term = make_constant Signature.initial ("F", [])

let make_binary operator (l, r) = make_applications (operator, [l; r])

(** The operands of an application of the binary connective [s], if the term
    is one. *)
let as_binary s = function
  | Application (Application (Constant (s', _), l, _), r, _) when symbol_equal s s' -> Some (l, r)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** The operands of an application of the binary connective [s]. *)
let dest_binary s tm =
  match as_binary s tm with
  | Some operands -> operands
  | None -> Refusal.refuse ("dest_binary: the term is not an application of " ^ s.name)

let is_binary s tm = match tm with
  | Application (Application (Constant (s', _), _, _), _, _) -> symbol_equal s s'
  | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let conj_symbol = logical "/\\" and imp_symbol = logical "==>" and disj_symbol = logical "\\/"

let make_conjunction = make_binary (make_constant Signature.initial ("/\\", []))

let make_implication = make_binary (make_constant Signature.initial ("==>", []))

let make_disjunction = make_binary (make_constant Signature.initial ("\\/", []))

let make_iff (l, r) = make_equation (l, r)

let as_equation = as_binary eq_symbol

let as_conjunction = as_binary conj_symbol

let as_implication = as_binary imp_symbol

let as_disjunction = as_binary disj_symbol

let destruct_conjunction = dest_binary conj_symbol

let destruct_implication = dest_binary imp_symbol

let destruct_disjunction = dest_binary disj_symbol

let is_conjunction = is_binary conj_symbol

let is_implication = is_binary imp_symbol

let is_disjunction = is_binary disj_symbol

let neg_symbol = logical "~"

let make_negation t = make_application (make_constant Signature.initial ("~", []), t)

let destruct_negation tm =
  match tm with
  | Application (Constant (s, _), t, _) when symbol_equal s neg_symbol -> t
  | Variable _ | Constant _ | Application _ | Abstraction _ -> Refusal.refuse "destruct_negation: the term is not a negation"

let as_negation = function
  | Application (Constant (s, _), t, _) when symbol_equal s neg_symbol -> Some t
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let is_negation tm = match tm with Application (Constant (s, _), _, _) -> symbol_equal s neg_symbol | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let rec make_conjunctions = function
  | [] -> truth_term
  | [ c ] -> c
  | c :: cs -> make_conjunction (c, make_conjunctions cs)

(** A binder constant of the logic applied to an abstraction. *)
let mk_binder s (v, bod) = make_application (constant_at s (snd (destruct_variable v)), make_abstraction (v, bod))

(** The variable and body under the binder [s], if the term is one. *)
let as_binder s = function
  | Application (Constant (s', _), Abstraction (v, b, _), _) when symbol_equal s s' -> Some (var_term v, b)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** The variable and body under the binder [s]. *)
let dest_binder s tm =
  match as_binder s tm with
  | Some parts -> parts
  | None -> Refusal.refuse ("dest_binder: the term is not a quantification by " ^ s.name)

let forall_symbol = logical "!" and exists_symbol = logical "?" and uexists_symbol = logical "?!"

let make_forall = mk_binder forall_symbol

let make_exists = mk_binder exists_symbol

let make_unique_exists = mk_binder uexists_symbol

let as_forall = as_binder forall_symbol

let as_exists = as_binder exists_symbol

let as_unique_exists = as_binder uexists_symbol

let destruct_forall = dest_binder forall_symbol

let destruct_exists = dest_binder exists_symbol

let destruct_unique_exists = dest_binder uexists_symbol

(** Whether a term is a quantification by the binder [s]. *)
let is_binder s tm = match tm with Application (Constant (s', _), Abstraction _, _) -> symbol_equal s s' | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let is_forall = is_binder forall_symbol

let is_exists = is_binder exists_symbol

let is_unique_exists = is_binder uexists_symbol

let make_iterated_forall (vs, bod) = List.fold_right (fun v b -> make_forall (v, b)) vs bod

(** The variables and body under an iterated binder [s]. *)
let rec strip_binder s tm =
  match tm with
  | Application (Constant (s', _), Abstraction (v, b, _), _) when symbol_equal s s' ->
      let vs, core = strip_binder s b in
      (var_term v :: vs, core)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> ([], tm)

let strip_forall = strip_binder forall_symbol

let strip_exists = strip_binder exists_symbol

(** The top connective of a proposition, told by the identity of its
    constant rather than by its name. *)
type connective =
  | Truth
  | Falsity
  | Conj of term * term
  | Disj of term * term
  | Imp of term * term
  | Neg of term
  | Eq of term * term
  | Forall of term * term
  | Exists of term * term
  | Uexists of term * term
  | Other

let truth_symbol = logical "T" and falsity_symbol = logical "F"

let connective tm =
  let is s s' = symbol_equal s s' in
  match tm with
  | Constant (s, _) when is s truth_symbol -> Truth
  | Constant (s, _) when is s falsity_symbol -> Falsity
  | Application (Application (Constant (s, _), l, _), r, _) when is s conj_symbol -> Conj (l, r)
  | Application (Application (Constant (s, _), l, _), r, _) when is s disj_symbol -> Disj (l, r)
  | Application (Application (Constant (s, _), l, _), r, _) when is s imp_symbol -> Imp (l, r)
  | Application (Application (Constant (s, _), l, _), r, _) when is s eq_symbol -> Eq (l, r)
  | Application (Constant (s, _), p, _) when is s neg_symbol -> Neg p
  | Application (Constant (s, _), Abstraction (v, b, _), _) when is s forall_symbol -> Forall (var_term v, b)
  | Application (Constant (s, _), Abstraction (v, b, _), _) when is s exists_symbol -> Exists (var_term v, b)
  | Application (Constant (s, _), Abstraction (v, b, _), _) when is s uexists_symbol -> Uexists (var_term v, b)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> Other

(** Whether a term applies one of the logic's quantifiers, to an abstraction
    or not. *)
let quantifies s tm = match tm with Application (Constant (s', _), _, _) -> symbol_equal s s' | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let is_universal = quantifies forall_symbol

let is_existential = quantifies exists_symbol

let is_unique_existential = quantifies uexists_symbol

let logical_symbols =
  [ eq_symbol; conj_symbol; disj_symbol; imp_symbol; neg_symbol; forall_symbol; exists_symbol; uexists_symbol ]

let is_logical_symbol s = List.exists (symbol_equal s) logical_symbols

let zero_term = make_constant Signature.initial ("Zero", [])

let make_successor t = make_application (make_constant Signature.initial ("Suc", []), t)

let context_union = Graded_trusted.Util.merge_uniq ~compare:term_compare

let variable_set vs = List.sort_uniq term_compare vs

let term_member tm l = List.exists (term_equal tm) l

let free_variables_each terms =
  let covered = Term_table.create 64 in
  let from_the_right = List.fold_left (fun found tm ->
      List.fold_left (fun found v ->
          if Term_table.mem covered v then found else (Term_table.replace covered v (); v :: found))
        found (List.rev (free_variables tm)))
      [] (List.rev terms) in
  from_the_right

let replacement theta tm = List.find_map (fun (t, v) -> if term_equal (var_term v) tm then Some t else None) theta

let replaces theta tm = List.exists (fun (_, v) -> term_equal (var_term v) tm) theta

let instantiate_variables_of tyi theta =
  match tyi with
  | [] -> theta
  | _ -> List.map (fun (t, v) -> (t, to_variable (instantiate tyi (var_term v)))) theta

let type_member ty l = List.exists (type_equal ty) l

exception Type_clash of simple_type * simple_type

let type_unify flexible substitution pairs =
  let module Bound = Map.Make (struct type t = simple_type let compare = type_compare end) in
  (* The substitution is kept triangular while the pairs are solved: a
     replacement may mention variables bound later.  A variable is resolved
     through it when it is met, and its binding is then replaced by the
     resolved type, so that each is resolved once and the work depends on the
     types met and not on how many variables are bound, where rewriting every
     replacement at each binding takes time quadratic in their number.  The
     result is idempotent. *)
  let bound = ref (List.fold_left (fun bound (value, variable) -> Bound.add (variable : type_variable :> simple_type) value bound)
                     Bound.empty (List.rev substitution)) in
  let rec resolve ty = match List.filter (fun variable -> Bound.mem variable !bound) (type_variables ty) with
    | [] -> ty
    | variables -> substitute_types (List.map (fun variable -> resolved variable, to_type_variable variable) variables) ty
  and resolved variable =
    let value = resolve (Bound.find variable !bound) in
    bound := Bound.add variable value !bound;
    value in
  let rec solve introduced = function
    | [] -> introduced
    | (left, right) :: rest ->
        let left = resolve left and right = resolve right in
        if type_equal left right then solve introduced rest
        else
          let bind variable value =
            if type_member variable (type_variables value) then raise (Type_clash (left, right));
            bound := Bound.add variable value !bound;
            solve (variable :: introduced) rest in
          match left, right with
          | Type_variable _, _ when type_member left flexible -> bind left right
          | _, Type_variable _ when type_member right flexible -> bind right left
          | Type_application (c, xs, _), Type_application (d, ys, _) when symbol_equal c d && List.length xs = List.length ys ->
              solve introduced (List.combine xs ys @ rest)
          | (Type_variable _ | Type_application _), _ -> raise (Type_clash (left, right)) in
  let introduced = solve [] pairs in
  let settled variable = resolved variable, to_type_variable variable in
  List.map settled introduced @ List.map (fun (_, variable) -> settled (variable : type_variable :> simple_type)) substitution

let assoc_term tm l = List.find_map (fun (key, value) -> if term_equal key tm then Some value else None) l

let rec make_disjunctions = function
  | [] -> Refusal.refuse "make_disjunctions: empty"
  | [ d ] -> d
  | d :: ds -> make_disjunction (d, make_disjunctions ds)

let make_iterated_exists (vs, body) = List.fold_right (fun v b -> make_exists (v, b)) vs body

let rec split_n dest k tm =
  if k < 0 then invalid_arg "split_n: negative count"
  else if k = 0 then []
  else if k = 1 then [ tm ]
  else let l, r = dest tm in l :: split_n dest (k - 1) r

(** Strip abstractions from the outside in. *)
let strip_abstractions tm =
  let rec go acc = function
    | Abstraction (v, b, _) -> go (var_term v :: acc) b
    | (Variable _ | Constant _ | Application _) as body -> (List.rev acc, body)
  in
  go [] tm

(** Split a right-associated conjunction, preserving grouped left operands. *)
let strip_conjunctions tm =
  let rec go acc tm =
    if is_conjunction tm then let l, r = destruct_conjunction tm in go (l :: acc) r
    else List.rev (tm :: acc)
  in
  go [] tm

(** Split a right-associated disjunction. *)
let strip_disjunctions tm =
  let rec go acc tm =
    if is_disjunction tm then let l, r = destruct_disjunction tm in go (l :: acc) r
    else List.rev (tm :: acc)
  in
  go [] tm

(** The antecedents of an iterated implication, and what it concludes. *)
let strip_implications tm =
  let rec go acc tm =
    if is_implication tm then let a, c = destruct_implication tm in go (a :: acc) c
    else (List.rev acc, tm)
  in
  go [] tm

(** The first [n] antecedents of an iterated implication, and the rest. *)
let strip_n_implications n tm =
  let rec go acc n tm =
    if n = 0 then (List.rev acc, tm)
    else let a, c = destruct_implication tm in go (a :: acc) (n - 1) c
  in
  if n < 0 then invalid_arg "strip_n_implications: negative count" else go [] n tm

(** A pending count of a node, retaining the partial sum of an application. *)
type size_frame = Size_left of term * term | Size_right of term * int | Size_body of term

let term_size ?(step = Work_budget.step) ?(include_applications = false) ?(limit = max_int) root =
  let cap = if limit < 0 then 0 else if limit = max_int then max_int else limit + 1 in
  let add a b = if a >= cap - b then cap else a + b in
  let memo = Term_nodes.create 32 in
  let rec visit tm stack =
    step ();
    match Term_nodes.find_opt memo tm with
    | Some size -> deliver size stack
    | None ->
        match tm with
        | Application (f, x, _) -> visit f (Size_left (tm, x) :: stack)
        | Abstraction (_, body, _) -> visit body (Size_body tm :: stack)
        | Variable _ | Constant _ -> finish tm (min 1 cap) stack
  and finish tm size stack =
    Term_nodes.add memo tm size;
    deliver size stack
  and deliver size = function
    | [] -> size
    | Size_body original :: stack -> finish original (add size (min 1 cap)) stack
    | Size_left (original, x) :: stack ->
        let left = add size (if include_applications then min 1 cap else 0) in
        if left = cap then finish original cap stack
        else visit x (Size_right (original, left) :: stack)
    | Size_right (original, left) :: stack -> finish original (add left size) stack in
  if cap = 0 then 0 else visit root []

(** The name of the constant heading an iterated application, or [""] when
    its head is not a constant. *)
let head_name tm = match fst (strip_applications tm) with Constant ({ name; _ }, _) -> name | Variable _ | Application _ | Abstraction _ -> ""

(** Fresh type variables for [tys], one each, named after the originals and
    primed until no type variable of [avoid], and no other chosen here,
    has the name.  The result pairs each fresh variable with the one it
    replaces, ready for {!Kernel.instantiate}. *)
let rename_type_variables_apart ~avoid tys =
  let taken = ref avoid in
  let rec fresh name =
    let ty = make_type_variable name in
    if type_member ty !taken then fresh (name ^ "'")
    else (
      taken := ty :: !taken;
      ty)
  in
  List.map (fun ty -> (fresh (destruct_type_variable ty), to_type_variable ty)) tys

let as_function_type = function
  | Type_application (s, [ a; b ], _) when symbol_equal s function_symbol -> Some (a, b)
  | Type_variable _ | Type_application _ -> None

let as_constant = function
  | Constant (s, ty) -> Some (s.name, ty)
  | Variable _ | Application _ | Abstraction _ -> None

let symbol_of_constant = function
  | Constant (symbol, _) -> symbol
  | Variable _ | Application _ | Abstraction _ -> Internal_error.violated "a constant was expected"

let as_type = function
  | Type_application (s, args, _) -> Some (s.name, args)
  | Type_variable _ -> None

let as_application = function
  | Application (f, x, _) -> Some (f, x)
  | Variable _ | Constant _ | Abstraction _ -> None

let type_match_opt pattern actual sofar =
  match type_match pattern actual sofar with
  | matched -> Some matched
  | exception Refusal.Refused _ -> None

let instantiate_opt types term =
  match instantiate types term with
  | instance -> Some instance
  | exception Kernel.Refused _ -> None

let substitute_opt terms term =
  match substitute terms term with
  | result -> Some result
  | exception Kernel.Refused _ -> None

let declares_constant signature name = Option.is_some (constant_type_opt signature name)

let declares_type signature name = Option.is_some (type_arity_opt signature name)
