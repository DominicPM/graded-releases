(* Seeded random well-typed terms over the initial signature, and a de Bruijn
   reference for alpha-equivalence and substitution that is independent of the
   kernel's named-variable algorithms.  Names are drawn from a small pool at
   several types, so binders clash with each other and with free variables. *)

open Graded
open Kernel

let alpha = make_type_variable "α"

let fun_ty a b = Syntax.make_function_type (a, b)

let names = [ "x"; "y"; "z" ]

(* Argument types of generated applications and binders. *)
let argument_types = [ prop_type; alpha ]

let constants =
  let signature = Signature.initial in
  let at name theta = make_constant signature (name, theta) in
  [ at "T" []; at "F" []; at "~" []; at "/\\" []; at "==>" [];
    at "=" [ (prop_type, to_type_variable alpha) ]; at "=" [] ]

let pick state l = List.nth l (Random.State.int state (List.length l))

let domain_codomain = function
  | Type_application ({ name = "fun"; _ }, [ a; b ], _) -> Some (a, b)
  | _ -> None

(* A term of type [ty] of depth at most [depth]. *)
let rec term state depth ty =
  let leaf () =
    let fitting = List.filter (fun c -> type_equal (type_of c) ty) constants in
    let variable = make_variable (pick state names, ty) in
    if List.is_empty fitting || Random.State.bool state then variable else pick state fitting in
  let abstraction (a, b) = make_abstraction (make_variable (pick state names, a), term state (depth - 1) b) in
  let application () =
    let a = pick state argument_types in
    make_application (term state (depth - 1) (fun_ty a ty), term state (depth - 1) a) in
  if depth = 0 then leaf ()
  else match Random.State.int state 5, domain_codomain ty with
    | 0, _ -> leaf ()
    | (1 | 2), Some split -> abstraction split
    | _ -> application ()

(* Rebuild [tm] with every binder renamed at random from the pool, renaming
   its bound occurrences to match.  The result is alpha-equivalent to [tm]
   unless a new name captures a variable, which the reference decides. *)
let rebind state tm =
  let rec go env tm = match tm with
    | Variable { var_name = n; var_ty = ty; _ } -> (match List.find_map (fun ((m, ty'), n') -> if m = n && type_equal ty ty' then Some n' else None) env with Some n' -> make_variable (n', ty) | None -> tm)
    | Kernel.Constant _ -> tm
    | Application (f, x, _) -> make_application (go env f, go env x)
    | Abstraction ({ var_name = n; var_ty = ty; _ }, body, _) ->
        let n' = pick state names in
        make_abstraction (make_variable (n', ty), go (((n, ty), n') :: env) body) in
  go [] tm

(* Substitution by textual replacement, without renaming: it captures. *)
let rec naive_subst theta tm = match tm with
  | Variable _ -> (match List.find_opt (fun (_, v) -> term_equal (var_term v) tm) theta with Some (t, _) -> t | None -> tm)
  | Kernel.Constant _ -> tm
  | Application (f, x, _) -> make_application (naive_subst theta f, naive_subst theta x)
  | Abstraction (v, body, _) -> make_abstraction (var_term v, naive_subst (List.filter (fun (_, x) -> not (term_equal (var_term x) (var_term v))) theta) body)

(** Nameless terms: bound variables are indices counting enclosing binders. *)
type nameless =
  | Free of string * simple_type
  | Bound of int
  | Constant of string * simple_type
  | App of nameless * nameless
  | Lam of simple_type * nameless

let nameless tm =
  let rec index v i = function
    | [] -> None
    | w :: rest -> if term_equal w v then Some i else index v (i + 1) rest in
  let rec go env tm = match tm with
    | Variable { var_name = n; var_ty = ty; _ } -> (match index tm 0 env with Some i -> Bound i | None -> Free (n, ty))
    | Kernel.Constant (c, ty) -> Constant (c.name, ty)
    | Application (f, x, _) -> App (go env f, go env x)
    | Abstraction (v, body, _) -> Lam (v.var_ty, go (var_term v :: env) body) in
  go [] tm

(** Equality of nameless terms, comparing types by the kernel's equality. *)
let rec nameless_equal a b = match a, b with
  | Free (x, s), Free (y, t) | Constant (x, s), Constant (y, t) -> x = y && type_equal s t
  | Bound i, Bound j -> i = j
  | App (f, x), App (g, y) -> nameless_equal f g && nameless_equal x y
  | Lam (s, x), Lam (t, y) -> type_equal s t && nameless_equal x y
  | _ -> false

let alpha_equivalent a b = nameless_equal (nameless a) (nameless b)

(* Replacements have no loose indices, so no shifting is needed under binders. *)
let nameless_subst theta tm =
  let theta = List.map (fun (t, v) -> nameless (var_term v), nameless t) theta in
  let rec go tm = match tm with
    | Free _ -> (match List.find_map (fun (v, t) -> if nameless_equal v tm then Some t else None) theta with Some t -> t | None -> tm)
    | Bound _ | Constant _ -> tm
    | App (f, x) -> App (go f, go x)
    | Lam (ty, body) -> Lam (ty, go body) in
  go (nameless tm)

(* Type instantiation of the nameless form: bound variables have no names,
   so nothing can be captured. *)
let nameless_inst theta tm =
  let ty t = substitute_types theta t in
  let rec go = function
    | Free (n, t) -> Free (n, ty t)
    | Bound i -> Bound i
    | Constant (c, t) -> Constant (c, ty t)
    | App (f, x) -> App (go f, go x)
    | Lam (t, body) -> Lam (ty t, go body) in
  go (nameless tm)

(* Type instantiation by rebuilding with every type instantiated and no
   renaming: a bound variable can capture a free one that becomes equal. *)
let rec naive_inst theta tm = match tm with
  | Variable { var_name = n; var_ty = t; _ } -> make_variable (n, substitute_types theta t)
  | Kernel.Constant _ -> instantiate theta tm
  | Application (f, x, _) -> make_application (naive_inst theta f, naive_inst theta x)
  | Abstraction (v, body, _) -> make_abstraction (naive_inst theta (var_term v), naive_inst theta body)

let reference_free_variables tm =
  let rec go bound acc = function
    | Variable _ as x ->
        if List.exists (term_equal x) bound || List.exists (term_equal x) acc then acc else x :: acc
    | Kernel.Constant _ -> acc
    | Application (f, x, _) -> go bound (go bound acc f) x
    | Abstraction (v, body, _) -> go (var_term v :: bound) acc body in
  List.sort_uniq term_compare (go [] [] tm)

let summary_agrees ?(exact = ref 0) ?(over = ref 0) tm =
  let rec subterms acc tm = match tm with
    | Variable _ | Kernel.Constant _ -> tm :: acc
    | Application (f, x, _) -> subterms (subterms (tm :: acc) f) x
    | Abstraction (_, body, _) -> subterms (tm :: acc) body in
  List.for_all (fun u ->
      let bits = List.fold_left (fun bits v -> bits lor Summary.filter v) 0 (reference_free_variables u) in
      let filter = Summary.filter u in
      if filter = bits then incr exact else incr over;
      filter land bits = bits && Summary.closed u = (filter = 0)) (subterms [] tm)

(* A fully bracketed rendering naming every variable with its type, so a
   counterexample is legible without the pretty printer. *)
let rec show_type = function
  | Type_variable v -> v
  | Type_application (c, [], _) -> c.name
  | Type_application (c, args, _) -> c.name ^ "(" ^ String.concat ", " (List.map show_type args) ^ ")"

let rec show tm = match tm with
  | Variable { var_name = n; var_ty = ty; _ } -> n ^ ":" ^ show_type ty
  | Kernel.Constant (c, _) -> c.name
  | Application (f, x, _) -> "(" ^ show f ^ " " ^ show x ^ ")"
  | Abstraction (v, body, _) -> "(λ" ^ show (var_term v) ^ ". " ^ show body ^ ")"
