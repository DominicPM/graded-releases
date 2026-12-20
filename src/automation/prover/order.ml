[@@@warning "+4"]

(** A reduction order on first-order terms: weight, then the
    lexicographic order of Polish notation.

    Superposition needs a {e reduction order}: an order on terms that is
    well founded, stable under substitution and stable under context.  With
    one in hand the calculus may refuse an inference whose conclusion is no
    smaller than what it came from, and rewriting with an oriented equation
    terminates.

    The order here is a simplification of the Knuth--Bendix order, and not
    the textbook one.  Every symbol and every variable occurrence weighs
    one, so a term's weight is the number of symbols and variable
    occurrences in it, and [s > t] when

    - [s] weighs more than [t], and every variable occurs in [s] at least
      as often as in [t]; or
    - the two weigh the same, the same variable condition holds, and [s]
      comes first in the lexicographic order of the two terms written in
      Polish (prefix) notation: their symbols read left to right, the
      first place where they differ deciding, by the precedence of the two
      symbols there.

    The textbook order compares the arguments of two applications of one
    symbol recursively by the whole order, weights included; here, once the
    weights agree, the arguments are compared by the Polish order alone
    ({!structural}).  Since a symbol's arity is part of what identifies it,
    a term in Polish notation parses in only one way, so comparing the
    arguments in turn is the same as comparing the symbol sequences, and
    the first difference may lie deep inside the first argument.  Where
    that first difference has a variable on either side, the order
    declines, as it must: a substitution could put anything there.

    Why this is a reduction order:

    - {e Well founded.}  Weights are natural numbers.  Among terms of one
      weight, Polish sequences all have the same length, and the
      lexicographic order on sequences of one length over a well-founded
      alphabet is well founded.  The precedence is: the seen symbols are
      finitely many, those unseen are ordered below them by declaration
      stamp, a natural number, and the fixed variables are finitely many.
    - {e Stable under substitution.}  If every variable occurs in [s] at
      least as often as in [t], then substituting [σ] adds at least as much
      weight to [s] as to [t], so [sσ] still weighs at least as much.  If it
      weighs strictly more it is greater; if the same, the first difference
      in Polish notation lay at a place where both terms had a symbol and
      the same variables stood before it, so it is still the first
      difference, and decides the same way.
    - {e Stable under context.}  Placing [s] and [t] in the same context
      adds the same weight and the same variable occurrences to both, and
      leaves the first difference of their Polish sequences where it was.
    - {e The subterm property}, which makes it a simplification order:
      every symbol weighs at least one, so a proper subterm weighs less,
      and holds no variable its superterm does not.

    Every symbol weighing the same makes the Knuth--Bendix admissibility
    condition — a unary symbol of weight zero must be greatest — vacuous.

    A symbol of the ordering is a constant together with the number of
    arguments it is applied to and the type it is used at, so that a
    polymorphic constant at two instances is two symbols and [Eq] is
    exactly alpha-equivalence.  A free variable the problem holds fixed is
    a symbol too, since no substitution will replace it, and so is a type
    variable the comparison is told is rigid.

    The comparison is first-order.  A term holding a λ-abstraction, or a
    variable that is not fixed applied to arguments, is reported [Un] rather
    than guessed at.

    Nothing here is trusted: the order decides only which inferences are
    worth making, and every theorem is built afterwards through the
    kernel. *)

open Kernel

type cmp = Lt | Eq | Gt | Un

(** A symbol of the signature: a declared constant, or a free variable the
    problem holds fixed, which no substitution will ever replace and which
    is therefore as good as a constant. *)
type key = Declared of int | Fixed of string * simple_type

let key_compare a b =
  match (a, b) with
  | Declared x, Declared y -> Stdlib.compare x y
  | Declared _, Fixed _ -> -1
  | Fixed _, Declared _ -> 1
  | Fixed (x, s), Fixed (y, t) -> ( match String.compare x y with 0 -> type_compare s t | c -> c)

(** Symbols as keys.  A key holds a type, which is compared by
    {!Kernel.type_compare} rather than structurally. *)
module Keys = Map.Make (struct type t = key let compare = key_compare end)

(** Variables as a set: by name and type, which is how the kernel tells
    variables apart. *)
module Variables = Set.Make (struct
  type t = string * simple_type
  let compare (x, s) (y, t) = match String.compare x y with 0 -> type_compare s t | c -> c
end)

type t = {
  ranks : int Keys.t;  (** the rank of each symbol the problem uses *)
  fixed : Variables.t;  (** the free variables that are symbols *)
  step : unit -> unit;  (** request accounting for each traversal *)
}

(** Raised where a term leaves the first-order fragment the ordering is
    over.  It never escapes: {!compare} turns it into [Un]. *)
exception Higher_order

let is_fixed prec = function
  | Variable { var_name = x; var_ty = ty; _ } -> Variables.mem (x, ty) prec.fixed
  | Constant _ | Application _ | Abstraction _ -> false

(** The symbol at the head of an application, if it is one. *)
let head_key fixed = function
  | Constant (s, _) -> Some (Declared s.stamp)
  | Variable { var_name = x; var_ty = ty; _ } when Variables.mem (x, ty) fixed -> Some (Fixed (x, ty))
  | Variable _ | Application _ | Abstraction _ -> None

let strip_applications step tm =
  let rec go tm args =
    step ();
    match tm with Application (f, x, _) -> go f (x :: args) | Variable _ | Constant _ | Abstraction _ -> tm, args in
  go tm []

(** {2 The precedence}

    A symbol used at greater arity is greater; among those of equal arity a
    rarer symbol is greater, which keeps the symbols a problem turns on near
    the top where the ordering does the most work; and the declaration stamp
    or the fixed variable's name settles the rest, so that the answer does
    not depend on the order the problem arrived in. *)

let make ?(step = ignore) ?(fixed = []) tms =
  let fixed = Variables.of_list (List.filter_map (function
      | Variable { var_name = x; var_ty = ty; _ } -> Some (x, ty)
      | Constant _ | Application _ | Abstraction _ -> None) fixed) in
  let seen = ref Keys.empty in
  let record key arity =
    seen := Keys.update key (function
        | Some (a, n) -> Some (max a arity, n + 1)
        | None -> Some (arity, 1)) !seen
  in
  let rec visit tm =
    step ();
    match tm with
    | Abstraction (_, b, _) -> visit b
    | Variable _ | Constant _ | Application _ -> (
        let head, args = strip_applications step tm in
        List.iter visit args;
        match (head_key fixed head, head) with
        | Some key, _ -> record key (List.length args)
        | None, Abstraction _ -> visit head
        | None, (Variable _ | Constant _ | Application _) -> ())
  in
  List.iter visit tms;
  let greatest_first (k1, (a1, n1)) (k2, (a2, n2)) =
    if a1 <> a2 then Stdlib.compare a2 a1
    else if n1 <> n2 then Stdlib.compare n1 n2
    else key_compare k1 k2
  in
  let ordered = List.sort greatest_first (Keys.bindings !seen) in
  let total = List.length ordered in
  { ranks = Keys.of_list (List.mapi (fun i (key, _) -> (key, total - i)) ordered); fixed; step }

(** A symbol's place in the precedence.  One the precedence never saw is
    ranked below every one it did, and still apart from the others, so
    that the order stays total however it is used.  The ranks are finitely
    many, the fixed variables are the finitely many {!make} was told of, and
    the unseen declarations are ordered by stamp, a natural number, so this
    part of the precedence is well founded. *)
let rank_compare prec a b =
  match (Keys.find_opt a prec.ranks, Keys.find_opt b prec.ranks) with
  | Some r, Some q -> Stdlib.compare r q
  | Some _, None -> 1
  | None, Some _ -> -1
  | None, None -> key_compare a b

(** {2 Type instances}

    Two uses of one declaration at different types are different symbols,
    and are ordered by their types: by size, then by head — a rigid type
    variable below every constructor, two rigid variables by the length and
    then the spelling of their names, two constructors by stamp — then
    argument by argument.  A rigid type variable is one no substitution of
    the comparison's context will replace, so it is as good as a nullary
    constructor.  There are finitely many types of each size over the
    constructors below a given stamp and the names of a given length, so
    this is well founded.  A flexible type variable may yet become anything,
    so types that differ and hold one are left unordered, which is what
    keeps the whole order stable under type substitution. *)

let rec type_size step ty =
  step ();
  match ty with Type_variable _ -> 1 | Type_application (_, args, _) -> List.fold_left (fun n a -> n + type_size step a) 1 args

let rec rigid_type_order step a b =
  step ();
  let size = Stdlib.compare (type_size step a) (type_size step b) in
  if size <> 0 then size
  else
    match (a, b) with
    | Type_variable x, Type_variable y ->
        let length = Int.compare (String.length x) (String.length y) in
        if length <> 0 then length else String.compare x y
    | Type_variable _, Type_application _ -> -1
    | Type_application _, Type_variable _ -> 1
    | Type_application (c, xs, _), Type_application (d, ys, _) ->
        if c.stamp <> d.stamp then Stdlib.compare c.stamp d.stamp
        else
          let rec args xs ys =
            match (xs, ys) with
            | x :: xs, y :: ys -> ( match rigid_type_order step x y with 0 -> args xs ys | c -> c)
            | [], [] -> 0
            | [], _ :: _ -> -1
            | _ :: _, [] -> 1
          in
          args xs ys

(** [Some c] orders two types, [None] declines.  [flexible] is [None] when
    every type variable may be substituted. *)
let type_order step flexible a b =
  let flexible_in ty =
    match flexible with
    | None -> not (List.is_empty (type_variables ty))
    | Some flexible -> List.exists (fun tv -> List.exists (type_equal tv) flexible) (type_variables ty) in
  if type_equal a b then Some 0
  else if flexible_in a || flexible_in b then None
  else Some (rigid_type_order step a b)

(** {2 Weights and variable occurrences} *)

(** The number of symbols and variable occurrences, every symbol counting
    the same.  This is also where a term outside the fragment is caught, so
    that every later step may assume a first-order term. *)
let rec term_weight prec tm =
  prec.step ();
  match tm with
  | Variable _ | Constant _ -> 1
  | Abstraction _ -> raise Higher_order
  | Application _ ->
      let head, args = strip_applications prec.step tm in
      if Option.is_none (head_key prec.fixed head) then raise Higher_order;
      List.fold_left (fun acc a -> acc + term_weight prec a) 1 args

(** How often each variable that may be substituted occurs, as an
    association list ordered by nothing in particular. *)
let occurrences prec tm =
  let rec go tm acc =
    prec.step ();
    match tm with
    | Variable _ when is_fixed prec tm -> acc
    | Variable _ ->
        let rec bump = function
          | [] -> [ (tm, 1) ]
          | ((v, n) as entry) :: rest ->
              prec.step ();
              if alpha_equal v tm then (v, n + 1) :: rest
              else entry :: bump rest
        in
        bump acc
    | Constant _ -> acc
    | Abstraction _ -> raise Higher_order
    | Application (f, x, _) -> go f (go x acc)
  in
  go tm []

let count prec table v =
  match List.find_opt (fun (w, _) -> prec.step (); alpha_equal w v) table with Some (_, n) -> n | None -> 0

(** Whether the first term holds every variable of the second at least as
    often.  Without this a substitution could turn a greater term into a
    smaller one, and the order would not be stable. *)
let dominates prec a b = List.for_all (fun (v, n) -> count prec a v >= n) b

(** {2 The comparison}

    Weight decides where it can.  Where two terms weigh the same the head
    symbols are compared in the precedence — declaration, then arity, then
    type instance — and where those agree the arguments are compared in
    turn by {!structural} itself, not by the whole order: this is the
    lexicographic order of the Polish notation, whose first difference
    decides.  A variable is never greater than anything but itself: its
    weight is the least there is, and no structural case applies to it. *)

let of_int c = if c > 0 then Gt else if c < 0 then Lt else Eq

let rec structural prec flexible s t =
  prec.step ();
  if alpha_equal s t then Eq
  else
    let hs, sargs = strip_applications prec.step s and ht, targs = strip_applications prec.step t in
    match (head_key prec.fixed hs, head_key prec.fixed ht) with
    | Some a, Some b -> (
        match of_int (rank_compare prec a b) with
        | Eq -> (
            match of_int (Stdlib.compare (List.length sargs) (List.length targs)) with
            | Eq -> (
                match type_order prec.step flexible (type_of hs) (type_of ht) with
                | None -> Un
                | Some c -> ( match of_int c with Eq -> lexicographic prec flexible sargs targs | (Lt | Gt | Un) as other -> other))
            | (Lt | Gt | Un) as other -> other)
        | (Lt | Gt | Un) as other -> other)
    | (Some _ | None), _ -> Un

and lexicographic prec flexible sargs targs =
  match (sargs, targs) with
  | [], [] -> Eq
  | s :: srest, t :: trest -> (
      match structural prec flexible s t with Eq -> lexicographic prec flexible srest trest | (Lt | Gt | Un) as other -> other)
  | _ -> Un

let compare prec ?flexible_types s t =
  try
    let ws = term_weight prec s and wt = term_weight prec t in
    let os = occurrences prec s and ot = occurrences prec t in
    let decide side = match side with Gt -> if dominates prec os ot then Gt else Un | Lt -> if dominates prec ot os then Lt else Un | (Eq | Un) as r -> r in
    if ws > wt then decide Gt
    else if wt > ws then decide Lt
    else decide (structural prec flexible_types s t)
  with Higher_order -> Un

let greater prec ?flexible_types s t = compare prec ?flexible_types s t = Gt
