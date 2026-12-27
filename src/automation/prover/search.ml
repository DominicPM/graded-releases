[@@@warning "+4"]

(** Metavariables, unification and facts: the machinery the proof-search
    tactics share.

    A search instantiates a universal assumption, or an existential goal, at
    a term it does not yet know, so it puts a {e metavariable} there and
    fixes its value later, when a branch closes.  Against that stand the
    {e parameters}: the eigenvariables introduced for a universal goal or an
    existential assumption.  The rule that discharges a parameter — [generalise] or
    [choose] — requires it to be free nowhere else, so a metavariable may
    not be instantiated at a term mentioning a parameter that entered scope
    after it.  Each metavariable therefore records the parameters it is
    allowed to mention, and unification refuses a binding that breaks the
    discipline; this is what makes the reconstructed proof go through.

    A theorem's type variables are flexible only where they do not occur in
    its hypotheses or variable context. Specializing those conclusion-only
    variables leaves the theorem's actual dependencies unchanged.

    Nothing here is trusted: unification computes substitutions, and the
    kernel's instantiation rules check them. *)

open Kernel

(** Metavariables and flexible type variables are named [?0], [?1], ...,
    and parameters [@0], [@1], ....  The search generates every one of them,
    apart from the names the problem already uses. *)
let meta_char = '?'

let param_char = '@'

let var_name v = match v with Kernel.Variable { var_name = s; _ } -> s | Constant _ | Application _ | Abstraction _ -> invalid_arg "search: not a variable"

(* The names are kept in maps and sets rather than lists: a search asks
   whether a name is a metavariable at nearly every node of every term it
   looks at, and a search offered many rules makes thousands of
   metavariables before it starts, for the atoms that decide whether each
   rule connects. *)
module Names = Map.Make (String)
module Name_set = Set.Make (String)
module Formula_set = Set.Make (struct type t = term let compare = Kernel.alpha_compare end)

type env = {
  counter : int;  (** names generated so far *)
  avoid : Name_set.t;  (** the names the problem itself uses *)
  bind : term Names.t;  (** what each bound metavariable stands for *)
  tybind : simple_type Names.t;  (** and each bound type variable *)
  parameters : Name_set.t;
  type_metas : Name_set.t;
  scope : string list Names.t;  (** the parameters a metavariable may mention *)
}

type 'a step = { premises : 'a list; build : env -> thm list -> thm }

let assembled step proofs environment = step.build environment (List.map (fun proof -> proof environment) proofs)

let wrong_count () = Internal_error.violated "a search step received the wrong number of theorems"

let one = function [ theorem ] -> theorem | _ -> wrong_count ()

let two = function [ first; second ] -> (first, second) | _ -> wrong_count ()

let is_meta_name env s = Names.mem s env.scope
let is_param_name env s = Name_set.mem s env.parameters
let is_type_meta env s = Name_set.mem s env.type_metas
let is_meta env tm = match tm with Kernel.Variable { var_name = s; _ } -> is_meta_name env s | Constant _ | Application _ | Abstraction _ -> false
let is_param env tm = match tm with Kernel.Variable { var_name = s; _ } -> is_param_name env s | Constant _ | Application _ | Abstraction _ -> false

let new_env tms =
  let seen = Term_nodes.create 32 in
  let rec names found = function
    | [] -> found
    | tm :: rest ->
        Work_budget.step ();
        if Term_nodes.mem seen tm then names found rest
        else begin
          Term_nodes.add seen tm ();
          match tm with
          | Kernel.Variable { var_name = name; _ } -> names (name :: found) rest
          | Application (f, x, _) -> names found (f :: x :: rest)
          | Abstraction (v, b, _) -> names found (var_term v :: b :: rest)
          | Constant _ -> names found rest
        end in
  let names = names [] tms in
  let tynames = List.concat_map (fun tm -> List.map Syntax.destruct_type_variable (term_type_variables tm)) tms in
  { counter = 0; avoid = Name_set.of_list (names @ tynames); bind = Names.empty; tybind = Names.empty; parameters = Name_set.empty;
    type_metas = Name_set.empty; scope = Names.empty }

(** A name of the given kind that the problem does not use. *)
let fresh_name c env =
  let rec go n = if Name_set.mem (Printf.sprintf "%c%d" c n) env.avoid then go (n + 1) else n in
  let n = go env.counter in
  ({ env with counter = n + 1 }, Printf.sprintf "%c%d" c n)

let new_param env ty =
  let env, s = fresh_name param_char env in
  ({env with parameters = Name_set.add s env.parameters}, make_variable (s, ty))

let new_meta env ps ty =
  let env, s = fresh_name meta_char env in
  ({ env with scope = Names.add s (List.map var_name ps) env.scope }, make_variable (s, ty))

(** A fresh flexible type variable. *)
let new_tyvar env =
  let env, s = fresh_name meta_char env in
  ({env with type_metas = Name_set.add s env.type_metas}, make_type_variable s)

(** {2 Types} *)

let rec head_type env ty =
  match ty with
  | Type_variable s when is_type_meta env s -> (
      match Names.find_opt s env.tybind with Some ty' -> head_type env ty' | None -> ty)
  | Type_variable _ | Type_application _ -> ty

let rec subst_type env ty =
  match ty with
  | Type_variable s when is_type_meta env s -> (
      match Names.find_opt s env.tybind with Some ty' -> subst_type env ty' | None -> ty)
  | Type_application (c, args, _) -> apply_type c (List.map (subst_type env) args)
  | Type_variable _ -> ty

let resolve_type env ty = if Names.is_empty env.tybind then ty else subst_type env ty

let flexible_types env tys =
  List.fold_left (fun (env, acc) ty -> let env, v = new_tyvar env in (env, acc @ [ (v, to_type_variable ty) ])) (env, []) tys

let rec occurs_type env s ty =
  match ty with
  | Type_variable t -> t = s || (match Names.find_opt t env.tybind with Some ty' -> occurs_type env s ty' | None -> false)
  | Type_application (_, args, _) -> List.exists (occurs_type env s) args

let rec unify_type env ty ty' =
  (* Types of any other pair of shapes do not unify. *)
  match[@warning "-4"] (head_type env ty, head_type env ty') with
  | Type_variable s, Type_variable s' when s = s' -> Some env
  | Type_variable s, u when is_type_meta env s ->
      if occurs_type env s u then None else Some { env with tybind = Names.add s u env.tybind }
  | u, Type_variable s when is_type_meta env s ->
      if occurs_type env s u then None else Some { env with tybind = Names.add s u env.tybind }
  | Type_application (c, xs, _), Type_application (d, ys, _) when symbol_equal c d && List.length xs = List.length ys ->
      List.fold_left2 (fun e x y -> match e with None -> None | Some e -> unify_type e x y) (Some env) xs ys
  | _ -> None

(** {2 Terms} *)

let rec head env tm =
  match tm with
  | Kernel.Variable { var_name = s; _ } when is_meta_name env s -> (
      match Names.find_opt s env.bind with Some t -> head env t | None -> tm)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> tm

(** Instantiation goes through the kernel's own substitutions rather than
    rebuilding the term, so that a metavariable standing for a term whose
    variables a binder would capture is renamed apart, as it must be: the
    branch a metavariable came from has the goal's variables in scope, and
    an assumption below it may bind one of their names.  A replacement may
    itself mention a metavariable, so substitution is repeated until none is
    left, which terminates because no metavariable stands for a term
    mentioning itself.

    A metavariable that unification fixed at an abstraction, as a
    higher-order pattern's solution is, leaves a redex wherever it was
    applied, and unification already compared the terms as their reducts.
    So an instance in which a value that is an abstraction was put in is
    beta-normalised, and the terms unification equated are then equal.  The
    kernel's own instantiation leaves those redexes, so a theorem built by
    one is restated in this form by {!conform}.

    Most terms a search instantiates mention no metavariable at all —
    the goal's own formulae, and the facts it was handed — and for those
    the substitutions would rebuild nothing, so they are returned as they
    are after a walk that allocates nothing. *)
let rec flexible_type env ty =
  match ty with Type_variable s -> is_type_meta env s | Type_application (_, args, _) -> List.exists (flexible_type env) args

let rec mentions_meta env tm =
  match tm with
  | Kernel.Variable { var_name = s; var_ty = ty; _ } -> is_meta_name env s || flexible_type env ty
  | Kernel.Constant (_, ty) -> flexible_type env ty
  | Application (f, x, _) -> mentions_meta env f || mentions_meta env x
  | Kernel.Abstraction (v, b, _) -> mentions_meta env (var_term v) || mentions_meta env b

let instantiate env tm =
  match (Names.is_empty env.bind, Names.is_empty env.tybind) with
  | true, true -> tm
  | _ when not (mentions_meta env tm) -> tm
  | _ ->
      let tysub = Names.fold (fun s ty acc -> (subst_type env ty, to_type_variable (make_type_variable s)) :: acc) env.tybind [] in
      let types t = if List.is_empty tysub then t else instantiate tysub t in
      (* Only the metavariables a term mentions are looked up, and each
         round replaces them by their values together; a value may mention
         others, so the rounds go on until none is left. *)
      let abstraction = ref false in
      let rec go tm =
        match
          List.filter_map
            (fun v ->
              match v with
              | Kernel.Variable { var_name = s; _ } when is_meta_name env s -> (
                  match Names.find_opt s env.bind with
                  | Some t ->
                      let t = types t in
                      if type_equal (type_of t) (type_of v) then (
                        (match t with Kernel.Abstraction _ -> abstraction := true | Variable _ | Constant _ | Application _ -> ());
                        Some (t, to_variable v))
                      else None
                  | None -> None)
              | Variable _ | Constant _ | Application _ | Abstraction _ -> None)
            (free_variables tm)
        with
        | [] -> tm
        | active -> go (substitute active tm)
      in
      let instance = go (types tm) in
      if !abstraction then Matching.beta_norm instance else instance

(** Alpha-equivalence of two terms under the bindings, without building
    either instance: the kernel terms {!instantiate} makes cost as much as
    the rest of a search step, and comparing is what a search does most.  A
    metavariable met under a binder is left to {!instantiate}, which renames
    what its value would otherwise capture. *)
let equal env t u =
  let variable name ty = function
    | Kernel.Variable { var_name = other; var_ty = other_ty; _ } -> String.equal name other && type_equal (resolve_type env ty) (resolve_type env other_ty)
    | Constant _ | Application _ | Abstraction _ -> false in
  let rec go bound t u =
    let t' = head env t and u' = head env u in
    (* Terms of any other pair of shapes are not equal. *)
    match[@warning "-4"] (t', u') with
    | Kernel.Variable { var_name = a; var_ty = ta; _ }, Kernel.Variable { var_name = b; var_ty = tb; _ } -> (
        match List.find_opt (fun (x, y) -> variable a ta x || variable b tb y) bound with
        | Some (x, y) -> variable a ta x && variable b tb y
        | None -> String.equal a b && type_equal (resolve_type env ta) (resolve_type env tb))
    | Kernel.Constant (a, ta), Kernel.Constant (b, tb) -> symbol_equal a b && type_equal (resolve_type env ta) (resolve_type env tb)
    | Application (f, x, _), Application (g, y, _) -> go bound f g && go bound x y
    | Kernel.Abstraction _, Kernel.Abstraction _ when not (Names.is_empty env.bind) || not (Names.is_empty env.tybind) ->
        (* Instantiate the enclosing binders, not just a replaced body:
           a replacement or a type substitution may require the kernel
           to rename them to keep a free variable free. *)
        Kernel.alpha_equal (instantiate env t') (instantiate env u')
    | Kernel.Abstraction (v, b, _), Kernel.Abstraction (w, c, _) ->
        type_equal v.var_ty w.var_ty && go ((Kernel.var_term v, Kernel.var_term w) :: bound) b c
    | _ -> false
  in
  t == u || go [] t u

(** Visit each variable free in a term under the bindings, following them
    without building the instance: a binding's value contributes the
    variables free in it, however many times the metavariable occurs, and
    {!instantiate} would rename any binder that could capture them. *)
let iter_free env visit tm =
  let followed = ref Name_set.empty in
  let rec within tm = List.iter variable (free_variables tm)
  and variable v =
    Work_budget.step ();
    let name = var_name v in
    match if is_meta_name env name then Names.find_opt name env.bind else None with
    | None -> visit v
    | Some value ->
        if not (Name_set.mem name !followed) then begin
          followed := Name_set.add name !followed;
          within value
        end in
  within tm

(** The metavariables and parameters free in a term, following the
    bindings.  A parameter's name may also be bound, where a search rule
    quantifies over a name it has made sure is fresh; its bound occurrences
    are not counted. *)
let collect env tm acc =
  let found = ref acc and names = ref (Name_set.of_list (List.map var_name acc)) in
  iter_free env (fun v ->
      let name = var_name v in
      if (is_meta_name env name || is_param_name env name) && not (Name_set.mem name !names) then begin
        names := Name_set.add name !names;
        found := make_variable (name, resolve_type env (type_of v)) :: !found
      end) tm;
  !found

let params env tms = List.filter (is_param env) (List.fold_left (fun acc tm -> collect env tm acc) [] tms)

(** Whether a metavariable occurs free after the current capture-avoiding
    substitution. Bound occurrences do not make a cyclic binding. *)
let occurs env name ty tm =
  let resolved = resolve_type env ty and found = ref false in
  iter_free env (fun v -> if String.equal (var_name v) name && type_equal (resolve_type env (type_of v)) resolved then found := true) tm;
  !found

(** The parameters a metavariable may mention. *)
let allowed env s = match Names.find_opt s env.scope with Some l -> l | None -> []

(** Cut a metavariable's parameters down to those a narrower one allows:
    binding [?x] at a term mentioning [?y] lets [?y] reach the proof at
    [?x]'s position, so [?y] inherits [?x]'s restriction. *)
let restrict env s names =
  match Names.find_opt s env.scope with
  | None -> env
  | Some l -> { env with scope = Names.add s (List.filter (fun n -> List.mem n names) l) env.scope }

(** Without [scoped], the parameter discipline is not enforced: what is
    left is whether the two terms have a common instance at all. *)
let bind_meta ~scoped env s ty t =
  match unify_type env ty (type_of t) with
  | None -> None
  | Some env ->
      if occurs env s ty t then None
      else if not scoped then Some { env with bind = Names.add s t env.bind }
      else
        let vs = collect env t [] in
        let names = allowed env s in
        if List.exists (fun v -> is_param env v && not (List.mem (var_name v) names)) vs then None
        else
          let env = List.fold_left (fun env v -> if is_meta env v then restrict env (var_name v) names else env) env vs in
          Some { env with bind = Names.add s t env.bind }

(** The function at the head of a term's applications, found without
    taking them apart. *)
let rec spine_head = function Application (f, _, _) -> spine_head f | (Kernel.Variable _ | Constant _ | Abstraction _) as tm -> tm

(** A term with its head metavariables replaced and the redexes that
    exposes at its head reduced: [?f a], once [?f] stands for [λx. b], is
    [b[a/x]].  Only the redexes a metavariable's value makes are reduced,
    as {!instantiate} reduces them; a redex the term was written with is
    compared as it stands.  Unification asks this of every pair of
    subterms it meets, so an application is taken apart only where its
    head is a metavariable. *)
let rec head_reduced env tm =
  let tm = head env tm in
  match tm with
  | Application _ -> (
      match spine_head tm with
      | Kernel.Variable { var_name = s; _ } when is_meta_name env s && Names.mem s env.bind ->
          (* The value takes as many of the arguments as it binds.  Both are
             instantiated first: a binder's type and its argument's may be
             written with different flexible type variables, which only the
             bindings make the same. *)
          let f, arguments = Syntax.strip_applications tm in
          let rec apply value arguments =
            match value, arguments with
            | Kernel.Abstraction (v, body, _), argument :: rest -> apply (substitute [ (argument, v) ] body) rest
            | (Kernel.Variable _ | Constant _ | Application _ | Abstraction _), _ -> Syntax.make_applications (value, arguments) in
          head_reduced env (apply (instantiate env f) (List.map (instantiate env) arguments))
      | Variable _ | Constant _ | Application _ | Abstraction _ -> tm)
  | Variable _ | Constant _ | Abstraction _ -> tm

(** [?f p₁ … pₙ], an unbound metavariable applied to distinct parameters:
    a higher-order pattern, as the metavariable and the parameters. *)
let pattern env tm =
  match tm, spine_head tm with
  | Application _, Kernel.Variable { var_name = s; var_ty = ty; _ } when is_meta_name env s && not (Names.mem s env.bind) ->
      let arguments = List.map (head env) (snd (Syntax.strip_applications tm)) in
      let rec distinct seen = function
        | [] -> true
        | Kernel.Variable { var_name = name; _ } :: rest when is_param_name env name ->
            not (Name_set.mem name seen) && distinct (Name_set.add name seen) rest
        | (Kernel.Variable _ | Constant _ | Application _ | Abstraction _) :: _ -> false in
      if distinct Name_set.empty arguments then Some (s, ty, arguments) else None
  | (Kernel.Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

let rec unify_in ?(patterns = true) ~scoped env t u =
  if not patterns then first_order ~patterns ~scoped env (head env t) (head env u)
  else
    let t = head_reduced env t and u = head_reduced env u in
    match first_order ~patterns ~scoped env t u with
    | Some _ as found -> found
    | None ->
        (* Miller's patterns: [?f p₁ … pₙ] is [u] where [?f] is
           [λp₁ … pₙ. u], as [rule]'s higher matching reads [λt. f t + g t]
           against [λt. t + c]. No metavariable may mention the parameters,
           so only with them abstracted can [u] be [?f]'s value; the
           parameters left in it are refused as ever. *)
        let solve found other = match found with
          | Some (s, ty, parameters) ->
              bind_meta ~scoped env s ty (Syntax.make_abstractions (parameters, instantiate env other))
          | None -> None in
        match solve (pattern env t) u with
        | Some _ as found -> found
        | None -> solve (pattern env u) t

and first_order ~patterns ~scoped env t u =
  let unify = unify_in ~patterns ~scoped in
  (* Terms of any other pair of shapes do not unify. *)
  match[@warning "-4"] (t, u) with
  | Kernel.Variable { var_name = s; var_ty = ty; _ }, Kernel.Variable { var_name = s'; var_ty = ty'; _ } when is_meta_name env s && s = s' -> unify_type env ty ty'
  | Kernel.Variable { var_name = s; var_ty = ty; _ }, _ when is_meta_name env s -> bind_meta ~scoped env s ty u
  | _, Kernel.Variable { var_name = s; var_ty = ty; _ } when is_meta_name env s -> bind_meta ~scoped env s ty t
  | Application (f, x, _), Application (g, y, _) -> ( match unify env f g with None -> None | Some env -> unify env x y)
  | Kernel.Abstraction (v, b, _), Kernel.Abstraction (v', b', _) -> (
      (* A parameter no metavariable may mention stands for both binders at
         once, so alpha-equivalence is respected and neither body's variable
         can escape into an instantiation. *)
      match unify_type env v.var_ty v'.var_ty with
      | None -> None
      | Some env ->
          let env, parameter = new_param env v.var_ty in
          unify env (substitute [ (parameter, v) ] b)
            (substitute [ (make_variable (var_name parameter, v'.var_ty), v') ] b'))
  | Kernel.Variable { var_name = a; var_ty = ta; _ }, Kernel.Variable { var_name = b; var_ty = tb; _ } when a = b -> unify_type env ta tb
  | Kernel.Constant (a, ta), Kernel.Constant (b, tb) when symbol_equal a b -> unify_type env ta tb
  | Kernel.Abstraction (v, b, _), other when patterns -> eta_expanded ~scoped env v b other
  | other, Kernel.Abstraction (v, b, _) when patterns -> eta_expanded ~scoped env v b other
  | _ -> None

(** [λv. b] against a term [other] that is not an abstraction, as against
    its eta-expansion [λv. other v]: a pattern's solution such as [λt. c - t]
    is met in its eta-short form [(-) c] wherever a term has been
    eta-contracted. Both bodies are compared at a parameter no metavariable
    may mention, as two abstractions are. *)
and eta_expanded ~scoped env v b other =
  match Syntax.as_function_type (type_of other) with
  | Some (domain, _) -> (
      match unify_type env domain v.var_ty with
      | None -> None
      | Some env ->
          let env, parameter = new_param env domain in
          unify_in ~patterns:true ~scoped env
            (substitute [ (make_variable (var_name parameter, v.var_ty), v) ] b)
            (make_application (other, parameter)))
  | None -> None

let unify ?patterns env t u = unify_in ?patterns ~scoped:true env t u

(* Per domain: a search runs within one, and a refusal in a search on
   another domain must not stop this one remembering its failures. *)
let refusals = Domain.DLS.new_key (fun () -> ref 0)

let refuse () = incr (Domain.DLS.get refusals)

let refused () = !(Domain.DLS.get refusals)

type imprint = {
  values : (string * term) list;  (** what each older metavariable bound since stands for, in the order of their names *)
  types : (string * simple_type) list;  (** and each older type variable bound since *)
  before : string list Names.t;  (** the older metavariables *)
  scopes : string list Names.t;  (** the parameters each may mention now *)
}

(* A binding is never undone or replaced, so what a name bound in [env]
   stands for follows from what the unbound ones it mentions have come to
   stand for: only the names bound since are compared, and instantiated. *)
let imprint env reached =
  (* A name is older than [env] when its number is below the counter the
     environment had reached. *)
  let older s = match int_of_string_opt (String.sub s 1 (String.length s - 1)) with Some n -> n < env.counter | None -> true in
  let since bound now = Names.fold (fun s value acc ->
      if older s && not (Names.mem s bound) then (s, value) :: acc else acc) now [] in
  let rec values stated = function
    | [] -> Some stated
    | (s, bound) :: rest ->
        let t = instantiate reached (make_variable (s, type_of bound)) in
        if List.for_all (fun v -> older (var_name v)) (collect reached t []) then values ((s, t) :: stated) rest else None in
  Option.map (fun values ->
      { values; types = List.map (fun (s, ty) -> s, subst_type reached ty) (since env.tybind reached.tybind);
        before = env.scope; scopes = reached.scope })
    (values [] (since env.bind reached.bind))

let equal_imprint a b =
  let same equal (s, x) (s', y) = String.equal s s' && equal x y in
  a == b
  || (List.equal (same Kernel.alpha_equal) a.values b.values
      && List.equal (same type_equal) a.types b.types
      && (a.scopes == b.scopes || Names.for_all (fun s _ -> Names.find_opt s a.scopes = Names.find_opt s b.scopes) a.before))

let same_effect env e1 e2 =
  match imprint env e1 with
  | None -> false
  | Some first -> ( match imprint env e2 with Some second -> equal_imprint first second | None -> false)

(** {2 Connections}

    An instance of a universal can only take part in a proof through one of
    its atoms, so an instance none of whose atoms unifies with an atom
    already in play cannot yet be of use: the connection condition of the
    connection calculi.  An instance that would connect only to a later
    instance is taken after that one rather than before, so the searches
    use this to leave alone the facts that have nothing to do with the goal.
    What it gives up is a proof that never reaches the goal: facts that
    contradict one another on their own, which a connection calculus
    starting from the goal does not find either.

    An atom whose head is a metavariable — the [thesis] of an elimination
    rule, or the [R x y] of a law about every relation [R] — unifies with
    nearly anything, and so says nothing about whether its formula is
    relevant; only atoms with a fixed head count.  A formula with none of
    those, like an induction principle over an arbitrary predicate, never
    connects: it would be relevant to everything alike. *)

let atoms env ps tms =
  let rec go env acc tm =
    let tm = head env tm in
    match Syntax.connective tm with
    | Syntax.Truth | Syntax.Falsity -> (env, acc)
    | Syntax.Conj (p, q) | Syntax.Disj (p, q) | Syntax.Imp (p, q) ->
        let env, acc = go env acc p in
        go env acc q
    | Syntax.Eq (p, q) when type_equal (type_of p) prop_type ->
        let env, acc = go env acc p in
        go env acc q
    | Syntax.Neg p -> go env acc p
    | Syntax.Forall (v, b) | Syntax.Exists (v, b) | Syntax.Uexists (v, b) ->
        let env, y = new_meta env ps (type_of v) in
        go env acc (substitute [ (y, to_variable v) ] b)
    | Syntax.Eq _ | Syntax.Other -> (env, tm :: acc)
  in
  List.fold_left (fun (env, acc) tm -> go env acc tm) (env, []) tms

(** {3 The atoms in play, indexed by head}

    A search asks of every rule whether it connects, and a rule has several
    atoms, so comparing each with every atom in play would cost the product
    of the three.  But two atoms whose heads are different constants, or
    different variables that are not metavariables, or a constant and such
    a variable, never unify: unification of two applications begins with
    their heads, and none of those pairs has a common instance.  Nor does a
    λ-abstraction at the head unify with a constant or a variable.  So the
    atoms in play are kept in a table by head, and an atom is unified only
    with those under its own head and those whose head is a metavariable,
    which may stand for anything.  The answer is the one comparing with
    every atom would give; only the comparisons that must fail are not
    made. *)

type head_key = Constant of int | Variable of string | Abstraction

type known = { by_head : (head_key, term list) Hashtbl.t; flexible : term list }

let head_of env x = head env (fst (Syntax.strip_applications (head_reduced env x)))

let head_key env = function
  | Kernel.Constant (c, _) -> Some (Constant c.stamp)
  | Kernel.Variable { var_name = s; _ } when not (is_meta_name env s) -> Some (Variable s)
  | Kernel.Abstraction _ -> Some Abstraction
  | Variable _ | Application _ -> None

let index env atoms =
  let by_head = Hashtbl.create 16 in
  let flexible =
    List.fold_left
      (fun flexible k ->
        match head_key env (head_of env k) with
        | Some key ->
            Hashtbl.replace by_head key (k :: Option.value ~default:[] (Hashtbl.find_opt by_head key));
            flexible
        | None -> k :: flexible)
      [] atoms
  in
  { by_head; flexible }

(** {2 Symmetry} *)

let reversed env p =
  (* Only an equation between non-propositions can be read backwards. *)
  match[@warning "-4"] Syntax.connective (head env p) with
  | Syntax.Eq (l, r) when not (type_equal (type_of l) prop_type) -> Some (Syntax.make_equation (r, l))
  | _ -> None

(* An equation connects read either way round, as an assumed one closes a
   goal and matches an antecedent: a rule [[] ++ ys = ys] is relevant to an
   antecedent [xs = p ++ ys] that needs its reverse. *)
let connects env known xs =
  List.exists (fun x ->
      match head_key env (head_of env x) with
      | None -> false
      | Some key ->
          let readings = x :: Option.to_list (reversed env x) in
          let unifies k = List.exists (fun x -> Option.is_some (unify_in ~scoped:false env x k)) readings in
          List.exists unifies (Option.value ~default:[] (Hashtbl.find_opt known.by_head key))
          || List.exists unifies known.flexible) xs

(** {2 Atomic antecedents} *)

let atomic env tm =
  let open Syntax in
  (* Every other connective has rules of its own. *)
  match[@warning "-4"] connective (head env tm) with
  | Other | Uexists _ -> true
  | Eq (l, _) -> not (type_equal (type_of l) prop_type)
  | _ -> false

(** The antecedents are matched most constrained first: each node of the
    search filters every pending antecedent's surviving matchers under the
    environment reached, fails at once when one has none left, and branches
    on the one with fewest.  Unification only ever fails more under a larger
    environment, so a matcher that failed once is never tried again below
    that node.  Each node costs a step and every matcher tried polls for
    cancellation. *)
let simultaneous control env goals sk =
  let found = Array.make (List.length goals) None in
  let rec search env pending =
    Search_control.step control;
    let viable =
      List.map (fun (i, matchers) ->
          (i, List.filter_map (fun matcher ->
              Search_control.poll control;
              Option.map (fun reached -> (matcher, reached)) (matcher env)) matchers)) pending in
    if List.exists (fun (_, ways) -> List.is_empty ways) viable then None
    else
      match viable with
      | [] ->
          let proved = function Some proof -> proof | None -> Internal_error.violated "a matched premise has no proof" in
          sk env (List.map proved (Array.to_list found))
      | first :: others ->
          let i, ways = List.fold_left (fun ((_, best) as chosen) ((_, ways) as candidate) ->
              if List.compare_lengths ways best < 0 then candidate else chosen) first others in
          let rest = List.filter_map (fun (j, ways) -> if j = i then None else Some (j, List.map fst ways)) viable in
          List.find_map (fun (_, (env, witness)) ->
              found.(i) <- Some witness;
              search env rest) ways in
  search env (List.mapi (fun i matchers -> (i, matchers)) goals)

(** {2 Witnesses left open} *)

let inhabit env ~inhabitant ~ours th =
  List.fold_left (fun th v ->
      if ours v || not (is_meta env v) then th
      else match inhabitant (type_of v) with
        | Some t -> Conversion.instantiate_theorem [ (t, to_variable v) ] th
        | None -> th)
    th (context th)

let context_inhabitant (gl : Tactics.goal) ty = List.find_opt (fun v -> type_equal (type_of v) ty) gl.ctx

(** {2 Elimination rules} *)

let elimination_rule tm =
  let open Syntax in
  let rec prefix bound tm = match Syntax.as_forall tm with Some (v, b) -> prefix (v :: bound) b | None -> (bound, tm) in
  let rec conclusion tm = match Syntax.as_implication tm with Some (_, q) -> conclusion q | None -> tm in
  let bound, body = prefix [] tm in
  (* Only an implication has a first antecedent. *)
  match[@warning "-4"] connective body with
  | Imp (m, _) ->
      let atomic =
        (* Every other connective has rules of its own. *)
        match[@warning "-4"] connective m with
        | Other -> true
        | Eq (l, _) -> not (type_equal (type_of l) prop_type)
        | _ -> false
      in
      let thesis, _ = strip_applications (conclusion body) in
      atomic && List.exists (fun v -> alpha_equal v thesis) bound
  | _ -> false

(** {2 Substitution of equals} *)

let eliminable env l r =
  let variable tm = match head env tm with Kernel.Variable _ as v when not (is_meta env v) -> Some v | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
  let oriented =
    match (variable l, variable r) with
    | Some x, _ -> Some (x, r, false)
    | None, Some x -> Some (x, l, true)
    | None, None -> None
  in
  match oriented with
  | Some (x, t, flipped) ->
      let t = instantiate env t in
      if is_free_in x t || List.exists (is_meta env) (free_variables t) then None else Some (x, t, flipped)
  | None -> None

let template x z tm = substitute [ (z, to_variable x) ] tm

let rewriting e z template equation =
  let abstraction = instantiate e (make_abstraction (z, template)) in
  let cong = Conversion.apply_to_term abstraction equation in
  let back = Conversion.beta_conversion (Syntax.left_side (conclusion cong)) and forth = Conversion.beta_conversion (Syntax.right_side (conclusion cong)) in
  transitivity (Conversion.sym back) (transitivity cong forth)

(** {2 Theorems in the form instantiation gives} *)

let conform target th =
  let actual = conclusion th in
  if alpha_equal actual target then th
  else
    let to_target = Conversion.beta_normalise_conversion target and to_actual = Conversion.beta_normalise_conversion actual in
    let target' = Syntax.right_side (conclusion to_target) and actual' = Syntax.right_side (conclusion to_actual) in
    if alpha_equal target' actual' then equality_modus_ponens (transitivity to_actual (Conversion.sym to_target)) th
    else if Matching.eta_equal target' actual' then
      equality_modus_ponens
        (transitivity
           (transitivity to_actual (Matching.eta_conversion actual'))
           (Conversion.sym (transitivity to_target (Matching.eta_conversion target'))))
        th
    else Internal_error.violated "a search's theorem and the instance it proves differ by more than beta- and eta-conversion"

let witnessed goal witness th =
  let instance =
    match Syntax.as_exists goal with
    | Some (v, body) -> substitute [ (witness, to_variable v) ] body
    | None -> make_application (Syntax.operand goal, witness)
  in
  Logic.exists goal witness (conform instance th)

(** {2 Facts} *)

(** A theorem holds at every instance of its conclusion-only type variables.
    A proof may need more than one: [length xs] at [list α] and at
    [list β] both rest on one generic law.  So its type variables are not
    made flexible once for the whole search, which would let the first use
    fix them for every other, but afresh each time the search takes an
    instance ({!renew}).  The theorem is put back at the end by matching
    each hypothesis the proof rests on against its conclusion, types only
    ({!discharge_by_facts}): every instance is then discharged at its own types. *)
type fact = {
  formula : term;
  theorem : thm;
  flexible : simple_type list;
  instantiable : simple_type list;
}

let fact env th =
  let candidates = term_type_variables (conclusion th) in
  let fixed =
    if List.is_empty candidates then Name_set.empty
    else
      let add fixed tm =
        Work_budget.step ();
        List.fold_left (fun fixed ty ->
            Work_budget.step ();
            Name_set.add (Syntax.destruct_type_variable ty) fixed)
          fixed (term_type_variables tm) in
      List.fold_left add (List.fold_left add Name_set.empty (hypotheses th)) (context th) in
  let flexible = List.filter (fun ty ->
      Work_budget.step ();
      not (Name_set.mem (Syntax.destruct_type_variable ty) fixed)) candidates in
  match flexible with
  | [] -> (env, { formula = conclusion th; theorem = th; flexible = []; instantiable = [] })
  | tvs ->
      let env, subs =
        List.fold_left (fun (env, acc) tv -> let env, nv = new_tyvar env in (env, (nv, to_type_variable tv) :: acc)) (env, []) tvs in
      (env, { formula = Kernel.instantiate subs (conclusion th); theorem = th;
              flexible = List.map fst subs; instantiable = tvs })

let renew env f =
  if List.is_empty f.flexible then (env, f.formula)
  else
    let env, subs =
      List.fold_left (fun (env, acc) tv -> let env, nv = new_tyvar env in (env, (nv, to_type_variable tv) :: acc)) (env, []) f.flexible in
    (env, Kernel.instantiate subs f.formula)

(** The instantiation of the type variables of [pattern], if there is one,
    that makes it [tm] up to the names of bound variables.  The walk pairs
    bound variables binder by binder, so that it never matches a bound
    variable with a free one or with another binder's. *)
let type_instance pattern tm =
  let rec go bound tyi p t =
    (* Terms of any other pair of shapes do not match. *)
    match[@warning "-4"] (p, t) with
    | (Kernel.Variable { var_name = a; var_ty = ta; _ } as pv), (Kernel.Variable { var_name = b; var_ty = tb; _ } as tv) -> (
        match List.find_opt (fun (x, y) -> Kernel.alpha_equal x pv || Kernel.alpha_equal y tv) bound with
        | Some (x, y) when Kernel.alpha_equal x pv && Kernel.alpha_equal y tv -> Syntax.type_match ta tb tyi
        | Some _ -> raise Exit
        | None -> if String.equal a b then Syntax.type_match ta tb tyi else raise Exit)
    | Kernel.Constant (c, ta), Kernel.Constant (d, tb) when symbol_equal c d -> Syntax.type_match ta tb tyi
    | Application (f, x, _), Application (g, y, _) -> go bound (go bound tyi f g) x y
    | Kernel.Abstraction (v, b, _), Kernel.Abstraction (w, c, _) ->
        go ((Kernel.var_term v, Kernel.var_term w) :: bound) (Syntax.type_match v.var_ty w.var_ty tyi) b c
    | _ -> raise Exit
  in
  match go [] [] pattern tm with
  | tyi -> if Kernel.alpha_equal (Kernel.instantiate tyi pattern) tm then Some tyi else None
  | exception (Exit | Refusal.Refused _) -> None

(** The fact's theorem at the instance that concludes [h], if one does. *)
let proving f h =
  if List.is_empty f.flexible then if Kernel.alpha_equal (conclusion f.theorem) h then Some f.theorem else None
  else
    match type_instance (conclusion f.theorem) h with
    | Some tyi when List.for_all (fun (replacement, (variable : type_variable)) ->
          Work_budget.step ();
          let original = (variable :> simple_type) in
          type_equal original replacement || List.exists (type_equal original) f.instantiable) tyi ->
        Some (instantiate_type_variables tyi f.theorem)
    | _ -> None

let rests_on f th = List.exists (fun h -> Option.is_some (proving f h)) (hypotheses th)

let discharge_by_facts facts th =
  List.fold_left
    (fun th h -> match List.find_map (fun f -> proving f h) facts with Some proof -> Conversion.cut_hypothesis proof th | None -> th)
    th (hypotheses th)

(** {2 Facts beyond the bound}

    No proof a goal admits can use a fact whose {!Tactics.support} exceeds
    the goal's bound, since instantiating a theorem only raises its grade.
    So a search sets such facts aside before it starts, rather than find a
    proof with one and have it refused, and when it finds nothing, says
    that the facts it set aside were beyond the bound: the most telling
    reason it has. *)

let within_bound (g : Tactics.goal) ths = List.partition (fun th -> World.leq (Tactics.support th) g.bound) ths

let no_proof name (g : Tactics.goal) ~beyond reason =
  (match beyond with
   | [] -> ()
   | th :: rest -> Tactics.admit_grade name g (List.fold_left (fun gr th -> World.join gr (Tactics.support th)) (Tactics.support th) rest));
  Refusal.refuse reason

(** {2 List helpers} *)

let first_split ?(step = fun () -> ()) f l =
  let rec go acc l =
    match l with
    | [] -> None
    | x :: rest ->
        step ();
        let remainder () = List.fold_left (fun tail item -> step (); item :: tail) rest acc in
        ( match f x remainder with Some r -> Some r | None -> go (x :: acc) rest)
  in
  go [] l


(** {2 Canonical forms} *)

(** A quantified ancestor dictionary is not syntactically the root of a
    descendant's canonical projections. Settle such binders before the
    search's first-order unifier sees them, using the checked class routes
    already used by rule matching. Keep the generic theorem too: it may be
    needed at a carrier introduced later by the search. Specialisation and
    dictionary conversion both reconstruct through ordinary kernel rules.
    Without a recorded class no binder is a dictionary, so the goal is not
    traversed and nothing is charged. *)
let bound_dictionaries ?control dictionaries targets =
  if not (Dictionary_matching.has_classes dictionaries) then [] else
  let seen = Term_nodes.create 32 in
  let rec collect types = function
    | [] -> types
    | term :: rest ->
        Work_budget.step ();
        Option.iter Search_control.step control;
        if Term_nodes.mem seen term then collect types rest
        else begin
          Term_nodes.add seen term ();
          match term with
          | Kernel.Abstraction (v, body, _) ->
              let types = if Dictionary_matching.is_dictionary dictionaries (var_term v)
                  && not (List.exists (type_equal v.var_ty) types)
                then v.var_ty :: types else types in
              collect types (body :: rest)
          | Application (f, x, _) -> collect types (f :: x :: rest)
          | Kernel.Variable _ | Kernel.Constant _ -> collect types rest
        end in
  let types = collect [] targets in
  let _, parameters = List.fold_left (fun (env, parameters) ty ->
      let env, name = fresh_name 'd' env in
      env, make_variable (name, ty) :: parameters) (new_env targets, []) types in
  parameters

(* The instances of a rule at the dictionaries of the targets, whose roots
   are read once for every rule, and only once some rule quantifies a
   dictionary: a rule's own dictionaries are settled only where the targets
   carry one. *)
let dictionary_instances ?control dictionaries ~parameters targets roots th =
  let variables, _ = Syntax.strip_forall (conclusion th) in
  if not (List.exists (Dictionary_matching.is_dictionary dictionaries) variables)
     || Dictionary_matching.no_roots (Lazy.force roots) then []
  else
    let th = Rewrite.types_apart_from targets th in
    let variables, instance = Logic.specialise_all_variables targets th in
    let fixed = List.concat_map term_type_variables (hypotheses th @ context th @ free_variables (conclusion th)) in
    Dictionary_matching.settlements ?control dictionaries ~fixed ~flexible:variables (Lazy.force roots)
    |> Seq.map (fun ((terms, types) as substitution) ->
        let remaining = List.map (Kernel.instantiate types) variables
          |> List.filter (fun v -> not (Syntax.replaces terms v)) in
        let instance = Logic.generalise_list remaining (Conversion.instantiate_substitution substitution instance) in
        let parameters = List.filter (fun v -> List.exists (Kernel.alpha_equal v) (context instance)) parameters in
        Logic.generalise_list parameters instance)
    |> List.of_seq

let assumed_hypotheses (g : Tactics.goal) =
  let add available (_, theorem) =
      Work_budget.step ();
      List.fold_left (fun available hypothesis ->
          Work_budget.step ();
          Formula_set.add hypothesis available)
        (Formula_set.add (conclusion theorem) available) (hypotheses theorem) in
  List.fold_left add (List.fold_left add Formula_set.empty g.asl) g.ambient

(** A supplied theorem may depend on a premise introduced only inside the
    goal. Make that premise explicit before search, so the proof uses it in
    scope instead of adding it back after its logical discharge. *)
let conditional_fact available theorem =
  let missing hypothesis = not (Formula_set.mem hypothesis (Lazy.force available)) in
  let dependencies = hypotheses theorem in
  (* A supplied assumption F proves no new information when F is not in
     scope: closing it gives F ⇒ F. Keep such tautologies off the rule
     search, especially among a reasoner's introduction/elimination rules. *)
  if List.exists (fun hypothesis ->
      Work_budget.step ();
      Kernel.alpha_equal hypothesis (conclusion theorem) && missing hypothesis) dependencies then None
  else Some (List.fold_left (fun theorem hypothesis ->
      Work_budget.step ();
      if missing hypothesis then Logic.discharge hypothesis theorem else theorem)
    theorem dependencies)

let canonical_forms_tagged ?control dictionaries ~assumed tagged (g : Tactics.goal) =
  let conv = Conversion.then_conversion (Rewrite.ground_dictionaries_conversion dictionaries) Matching.binder_eta_conversion in
  let changed eq = not (Kernel.alpha_equal (Syntax.left_side (conclusion eq)) (Syntax.right_side (conclusion eq))) in
  let fix th = let eq = conv (conclusion th) in if changed eq then equality_modus_ponens eq th else th in
  let eq = conv g.w in
  let restore th = if changed eq then equality_modus_ponens (Conversion.sym eq) th else th in
  let targets = g.w :: g.ctx @ List.map (fun (_, th) -> conclusion th) g.asl in
  (* A dictionary introduced by a quantifier is not in the context yet.
     Lift its ancestor laws universally at that dictionary type instead. *)
  let parameters = bound_dictionaries ?control dictionaries targets in
  let targets = parameters @ targets in
  let roots = lazy (Dictionary_matching.roots ?control dictionaries
      (Syntax.make_conjunctions (List.map (fun tm -> Syntax.make_equation (tm, tm)) targets))) in
  (* Settlements that differ only by route ground to one instance: the
     preorder of the reals reached through its pseudo-order and resolved
     by its own instance are both [preorder_real] once grounded.  Each
     such instance is kept once, as every copy would be one more rule for
     the search to try at every level. *)
  let instances th =
    let distinct kept th =
      let same other = alpha_equal (conclusion other) (conclusion th)
        && List.equal alpha_equal (hypotheses other) (hypotheses th) in
      if List.exists same kept then kept else th :: kept in
    List.rev (List.fold_left distinct [] (List.map fix (dictionary_instances ?control dictionaries ~parameters targets roots th))) in
  let tag value fixed = List.map (fun th -> (th, value, fixed)) in
  let tagged = List.concat_map (fun (th, value) -> tag value true (instances th) @ tag value false [th]) tagged
    @ List.concat_map (fun (_, th) -> tag assumed true (instances th)) g.asl in
  let available = lazy (assumed_hypotheses g) in
  (* An instance is grounded already, unless a premise it rests on has
     been discharged into its conclusion since. *)
  (List.filter_map (fun (th, value, fixed) ->
       Option.map (fun th' -> ((if fixed && th' == th then th' else fix th'), value)) (conditional_fact available th)) tagged,
   { g with asl = List.map (fun (name, th) -> (name, fix th)) g.asl; w = Syntax.right_side (conclusion eq) }, restore)

let canonical_forms ?control dictionaries ths g =
  let tagged, g, restore = canonical_forms_tagged ?control dictionaries ~assumed:() (List.map (fun th -> (th, ())) ths) g in
  (List.map fst tagged, g, restore)

(** {2 Progress} *)

type progress = {
  engine : string;
  origin : int;
  mutable round : int;
  mutable bound : int;
  mutable instances : int;
  mutable warned : bool;
}

let progress control ~engine = { engine; origin = Search_control.used control; round = 0; bound = 0; instances = 0; warned = false }

let spent control p = Search_control.used control - p.origin

let begin_round p ~round ~bound = p.round <- round; p.bound <- bound

let note_instance p = p.instances <- p.instances + 1

let description control p =
  Printf.sprintf "%s used %d search steps through round %d of %d, taking %d instances of universal facts" p.engine
    (spent control p) p.round p.bound p.instances

(* A search that has spent this many steps in one invocation is rarely about
   to succeed: the proofs of the library take a few hundred. *)
let warn_after = 20_000

let tick control p =
  if (not p.warned) && spent control p >= warn_after then begin
    p.warned <- true;
    if Search_control.tracing control then
      Search_control.report control ~engine:p.engine
        (Printf.sprintf
           "warning: %s without a proof; a goal that cannot be proved from the facts given, such as one naming a variable \
            where an unimported theory declares a constant, searches until its budget is spent"
           (description control p))
  end

(* What to try where a search has no proof by the time it is stopped: the
   facts it is given are what it works from, and each level of depth
   multiplies what it tries. *)
let advice = "name the facts the proof needs, or give a smaller depth"

let exhausted control p limit =
  raise
    (Search_control.Resource_limit
       (Control_exception.extend limit (Printf.sprintf " (%s); %s" (description control p) advice)))

let long_search control p reason =
  if spent control p >= warn_after then Printf.sprintf "%s after %s; %s" reason (description control p) advice
  else reason

(** {2 Search control} *)

let deepen ~depth round =
  let in_span d =
    if Proof_trace.on () then
      Proof_trace.span Proof_trace.Depth (string_of_int d) (fun () -> Proof_trace.depth d; round d)
    else round d in
  let rec from d =
    if d > depth then None
    else match in_span d with
      | Some _ as found -> found
      | None -> from (d + 1) in
  from 0

(** {2 Finishing} *)

(** A search that has found a proof builds its theorem afterwards, and the
    kernel may still refuse a step of that: only a bug in the search can
    make it, so it is not an ordinary failure for an alternative to
    swallow. *)
let reconstruct name build =
  try build () with Refusal.Refused {reason; _} -> Internal_error.violated (name ^ ": the kernel refused the proof the search found: " ^ reason)

let conclude name (g : Tactics.goal) th =
  if not (Kernel.alpha_equal (conclusion th) g.w) then Internal_error.violated (name ^ ": the proof the search found has the wrong conclusion");
  (* A search generalises its parameters again under their own names, so
     the conclusion is renamed back to the goal's. *)
  let th = if conclusion th == g.w then th else equality_modus_ponens (Conversion.alpha (conclusion th) g.w) th in
  let available = lazy (assumed_hypotheses g) in
  if not (List.for_all (fun hypothesis -> Work_budget.step (); Formula_set.mem hypothesis (Lazy.force available)) (hypotheses th)) then
    Refusal.refuse (name ^ ": the proof rests on an assumption the goal does not make");
  if not (List.for_all (fun v -> Syntax.term_member v g.ctx) (context th)) then
    Refusal.refuse (name ^ ": the proof uses a variable the goal does not fix");
  Tactics.admit name g th;
  ([], fun _ -> th)
