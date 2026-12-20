open Libsail
open Ast
open Ast_util
module G = Graded
open Library_terms
open Context

type translation = {
  numeric : context -> Type_check.tannot exp -> G.term * kind;
  value : context -> Type_check.tannot exp -> G.term;
  computation : context -> Type_check.tannot exp -> G.term;
  effectful : Type_check.tannot exp -> bool;
}

(* Whether the definition being translated sequences a pure body that
   returns early. *)
let sequences_sums = ref false

let begin_definition () = sequences_sums := false

let sequences () = !sequences_sums

(* The variables a loop carries from one iteration to the next, as the
   rewrites leave them, a tuple of variables or [()]: the context [inner]
   with each rebound under its name, the pattern that binds them, and
   a builder for their values in [ctx] before the loop. The builder
   can ascribe the carrier when the loop body cannot infer it. A number
   keeps the kind of its value before the loop throughout. *)
let carried_variables t ctx inner carried =
  let rec variables (E_aux (aux, _) as exp) =
    match aux with
    | E_lit (L_aux (L_unit, _)) -> []
    | E_id id -> [(id, exp)]
    | E_typ (_, inner) -> variables inner
    | E_tuple parts -> List.concat_map variables parts
    | _ -> unsupported "the loop variables %s" (string_of_exp exp) in
  let carried = variables carried in
  let inner, names, initials =
    List.fold_left (fun (inner, names, initials) (id, exp) ->
      let sail = string_of_id id in
      let initial, kind =
        if is_integer (Type_check.env_of exp) (Type_check.typ_of exp) then (fun (term, kind) -> (term, Some kind)) (t.numeric ctx exp)
        else (t.value ctx exp, match List.assoc_opt sail ctx.locals with Some local -> local.kind | None -> None) in
      let initial ~ascribe =
        if not ascribe then initial else
        let carrier = match kind with
          | Some Natural -> "ℕ"
          | Some Integer -> Types.library "integer"
          | None -> Types.typ (Type_check.typ_of exp) in
        G.Ascription (initial, carrier) in
      let name = mark (variable_name sail) in
      (bind inner sail name kind, name :: names, initial :: initials)) (inner, [], []) carried in
  let pattern, initial =
    match (List.rev names, List.rev initials) with
    | [], _ -> (G.Wildcard, (fun ~ascribe:_ -> G.Literal "()"))
    | [single], [initial] -> (G.Variable single, initial)
    | several, initials ->
        use "product pattern";
        (G.Tuple_pattern (List.map (fun n -> G.Variable n) several),
         (fun ~ascribe -> G.Tuple (List.map (fun value -> value ~ascribe) initials))) in
  (inner, pattern, initial)

(* A [foreach] loop, as the rewrites leave it: [foreach#(start, stop,
   step, up, carried, body)], whose body binds the index under a test
   that only gives the index its type, and returns the new values of the
   carried variables. Its indices are [range_by start stop step], with the
   step negated for a loop that counts down; a pure loop is a [foldl] of
   its body over them, and a computation [for_each] of them. *)
let foreach t ctx ~monadic arguments =
  match arguments with
  | [start; stop; step; order; carried; body] ->
      let rec strip (E_aux (aux, _) as exp) = match aux with E_typ (_, inner) -> strip inner | _ -> exp in
      let up =
        match strip order with
        | E_aux (E_lit (L_aux (L_true, _)), _) -> true
        | E_aux (E_lit (L_aux (L_false, _)), _) -> false
        | _ -> unsupported "a loop whose direction is not a constant" in
      let bound, index, inner =
        match strip body with
        | E_aux (E_if (_, E_aux (E_let (bound, _, inner), _), _), _) when bound_id bound <> None ->
            (bound, Option.get (bound_id bound), inner)
        | _ -> unsupported "the loop body %s" (string_of_exp body) in
      let integer exp = coerce Integer (t.numeric ctx exp) in
      (* A loop by steps of one between natural bounds runs over an
         interval of naturals, written [[m ..< n]] when the last index is
         [n - 1] and [[m .. n]] otherwise, and reversed when it counts
         down; any other loop runs over [range_by start stop step]. *)
      let unit_step = match strip step with E_aux (E_lit (L_aux (L_num n, _)), _) -> Big_int.equal n (Big_int.of_int 1) | _ -> false in
      let low, high = if up then (start, stop) else (stop, start) in
      let interval =
        match (unit_step, t.numeric ctx low, t.numeric ctx high) with
        | true, (low, Natural), (high, kind) ->
            let one = G.Literal "1" in
            (match (high, kind) with
             | G.Infix (op, G.Apply (G.Library "of_nat", [last]), o), Integer when op.G.symbol = "-" && o = one ->
                 Some (G.Interval (low, last, false))
             | G.Infix (op, last, o), Natural when op.G.symbol = "-" && o = one -> Some (G.Interval (low, last, false))
             | high, Natural -> Some (G.Interval (low, high, true))
             | _ -> None)
        | _ -> None in
      let indices, index_kind =
        match interval with
        | Some interval -> ((if up then interval else library "reverse" [interval]), Natural)
        | None ->
            let step_term =
              if up then integer step
              else (use "integer negate"; G.Prefix (Library.name "integer negate", 10, integer step)) in
            (library "range_by" [integer start; integer stop; step_term], Integer) in
      let index_name = mark (variable_name (string_of_id index)) in
      let inner_ctx = bind ctx (string_of_id index) index_name (Some index_kind) in
      (* An index that is a width bounded at run time, as in Poly32Mod2's
         [data[i - 1 .. 0]], gives its size. *)
      let inner_ctx =
        match bound_kid bound with Some kid -> with_size inner_ctx (string_of_id index) kid | None -> inner_ctx in
      let inner_ctx, carried_pattern, initial = carried_variables t ctx inner_ctx carried in
      if monadic && ctx.early then
        (* A loop of a pure body whose steps may return early ends at the
           first return. *)
        library "fold_early" [G.Lambda ([carried_pattern; G.Variable index_name], t.computation (operand inner_ctx) inner); initial ~ascribe:false; indices]
      else if monadic then
        let body = t.computation (operand inner_ctx) inner in
        let rec fails = function
          | G.Apply (G.Library "fail", _) -> true
          | G.Sequence (_, next) | G.Bind (_, _, next) -> fails next
          | _ -> false in
        (* A guaranteed failure leaves the carrier polymorphic. Preserve
           the type of the source accumulator, including a prior choice. *)
        library "for_each" [indices; initial ~ascribe:(fails body); G.Lambda ([G.Variable index_name; carried_pattern], body)]
      else if carried_pattern = G.Wildcard then begin
        (* A pure loop that carries nothing computes nothing; its body is
           translated only for what it cannot express. *)
        ignore (t.value inner_ctx inner);
        G.Literal "()"
      end
      else library "foldl" [G.Lambda ([carried_pattern; G.Variable index_name], t.value inner_ctx inner); initial ~ascribe:false; indices]
  | _ -> unsupported "a loop with %d arguments" (List.length arguments)

(* A [while] or [until] loop with its termination measure, as the
   rewrites leave it: [while#t(condition, carried, body, measure)], whose
   condition, body and measure read the carried variables and whose body
   returns their new values. It is [while_loop] or [until_loop] of the
   carried variables' values and functions of them giving the measure,
   the condition and the body. Unbounded loops use the partial carrier. *)
let measured t ctx ~until arguments =
  match arguments with
  | [condition; carried; body; measure] ->
      let inner, pattern, initial = carried_variables t ctx ctx carried in
      let over term = G.Lambda ([pattern], term) in
      if t.effectful measure then unsupported "a loop measure with effects, %s" (string_of_exp measure);
      library (if until then "until_loop" else "while_loop")
        [initial ~ascribe:false; over (coerce Integer (t.numeric inner measure)); over (t.computation (operand inner) condition);
         over (t.computation (operand inner) body)]
  | _ -> unsupported "a measured loop with %d arguments" (List.length arguments)

let unbounded t ctx ~until arguments =
  match arguments with
  | [condition; carried; body] ->
      let inner, pattern, initial = carried_variables t ctx ctx carried in
      let over exp = G.Lambda ([pattern], t.computation (operand inner) exp) in
      library (if until then "partial until" else "partial while")
        [initial ~ascribe:false; over condition; over body]
  | _ -> unsupported "an unbounded loop with %d arguments" (List.length arguments)

(* Lift well-founded blocks where they meet a partial computation. A pending call
   marker denotes a callee whose result is already a partial computation. *)
let partial_body term =
  let bridge term = library "partial lift" [term] in
  let contains_partial term =
    List.exists (fun role -> List.mem role ["partial call"; "partial while"; "partial until"])
      (G.libraries term) in
  let require_value term =
    if contains_partial term then unsupported "unbounded control flow in a value" in
  let rec promote term =
    let choose original = function None -> bridge original | Some term -> term in
    let sequence pattern first rest =
      match promote first, promote rest with
      | None, None -> None
      | first_partial, rest_partial ->
          Some (library "partial bind" [choose first first_partial;
            G.Lambda ([pattern], choose rest rest_partial)]) in
    match term with
    | G.Apply (G.Library "partial call", [call]) -> require_value call; Some call
    | G.Apply (G.Library (("partial while" | "partial until") as role),
               [initial; G.Lambda (condition_args, condition); G.Lambda (body_args, body)]) ->
        require_value initial;
        Some (library role [initial; G.Lambda (condition_args, lift condition);
          G.Lambda (body_args, lift body)])
    | G.Bind (pattern, first, rest) -> sequence pattern first rest
    | G.Sequence (first, rest) -> sequence G.Wildcard first rest
    | G.Let (pattern, value, body) ->
        require_value value;
        Option.map (fun body -> G.Let (pattern, value, body)) (promote body)
    | G.If (condition, yes, no) ->
        require_value condition;
        (match promote yes, promote no with
         | None, None -> None
         | left, right -> Some (G.If (condition, choose yes left, choose no right)))
    | G.Case (scrutinee, arms) ->
        require_value scrutinee;
        let arms = List.map (fun (pattern, body) -> pattern, body, promote body) arms in
        if List.for_all (fun (_, _, partial) -> Option.is_none partial) arms then None
        else Some (G.Case (scrutinee, List.map (fun (pattern, body, partial) ->
          pattern, choose body partial) arms))
    | G.Ascription (body, typ) ->
        Option.map (fun body ->
          let prefix = "machine " in
          if not (String.starts_with ~prefix typ) then
            unsupported "unbounded control flow ascribed the type %s" typ;
          G.Ascription (body, "partial_" ^ typ)) (promote body)
    | G.Apply (G.Library ("function_body" | "lift_exceptions" as role), [body]) ->
        let partial = if role = "function_body" then "partial function body" else "partial lift exceptions" in
        Option.map (fun body -> library partial [body]) (promote body)
    | G.Apply (G.Library ("handle" | "handle_exceptions" as role),
               [body; G.Lambda (parameters, handler)]) ->
        (match promote body, promote handler with
         | None, None -> None
         | body_partial, handler_partial ->
             let partial = if role = "handle" then "partial handle" else "partial handle exceptions" in
             Some (library partial [choose body body_partial;
               G.Lambda (parameters, choose handler handler_partial)]))
    | G.Apply (G.Library "when", [condition; body]) ->
        require_value condition;
        Option.map (fun body ->
          G.If (condition, body, bridge (library "pure" [G.Literal "()"]))) (promote body)
    | _ ->
        if contains_partial term then unsupported "unbounded control flow within an unsupported computation";
        None
  and lift term =
    match promote term with Some term -> term | None -> bridge term in
  lift term

(* A pure body that searches a list for the first element passing a test
   and returns a value of it, or a default when none does:
   [let _ ← fold_early (λ_ i. if p then Inl r else Inr ()) () xs in Inr d],
   whose value at the function boundary is [case find (λi. p) xs of Just i
   ⇒ r | Nothing ⇒ d]. [fold_early] runs the steps from the front and the
   first return ends it, and [find] gives the first element that passes its
   test, so the two agree on every list. *)
let search = function
  | G.Bind (G.Wildcard,
            G.Apply (G.Library "fold_early",
                     [G.Lambda ([G.Wildcard; G.Variable i],
                                G.If (test, G.Apply (G.Library "early return", [found]),
                                      G.Apply (G.Library "early continue", [G.Literal "()"])));
                      G.Literal "()"; elements]),
            G.Apply (G.Library "early continue", [default])) ->
      use "sail constructor Some";
      use "sail constructor None";
      Some (G.Case (library "list find" [G.Lambda ([G.Variable i], test); elements],
                    [ (G.Constructor_pattern (Library.name "sail constructor Some", [G.Variable i]), found);
                      (G.Constructor_pattern (Library.name "sail constructor None", []), default) ]))
  | _ -> None

(* Whether a term sequences a computation. *)
let rec binds = function
  | G.Bind _ -> true
  | G.Name _ | G.Library _ | G.Literal _ -> false
  | G.Apply (f, arguments) -> binds f || List.exists binds arguments
  | G.Infix (_, l, r) | G.Sequence (l, r) -> binds l || binds r
  | G.Prefix (_, _, t) | G.Ascription (t, _) | G.Lambda (_, t) -> binds t
  | G.Tuple parts | G.List parts -> List.exists binds parts
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> binds a || binds b || binds c
  | G.Bit_read (a, b) -> binds a || binds b
  | G.Subrange_update (a, b, c, d) -> binds a || binds b || binds c || binds d
  | G.Interval (low, high, _) -> binds low || binds high
  | G.Let (_, v, body) -> binds v || binds body
  | G.Case (s, arms) -> binds s || List.exists (fun (_, body) -> binds body) arms

(* A pure body that returns early: a value of a sum, [Inl x] once it has
   returned [x] and [Inr y] when it goes on with [y], which the function
   boundary makes its result; a search is the case on what [find] finds. The
   body is simplified as any other term is ({!Simplify.simplify}). *)
let early_body t ctx body =
  let term = Simplify.simplify (t.computation { ctx with early = true } body) in
  match search term with
  | Some found -> found
  | None ->
      if binds term then begin use "sum sequencing"; sequences_sums := true end;
      library "pure_body" [term]

(* Replace constructor equality in an escaping body without rearranging its
   computations. Generated model enumerations do not require an equality
   instance: a match on the constructor decides the comparison. *)
let rec constructor_comparisons term =
  let walk = constructor_comparisons in
  match term with
  | G.Infix (op, l, r) ->
      let l, r = walk l, walk r in
      if op.G.symbol = G.equal.G.symbol || op.G.symbol = G.unequal.G.symbol then
        (match Simplify.constructor_tests (G.Infix (G.equal, l, r)) with
         | Some tests ->
             let yes, no = if op.G.symbol = G.equal.G.symbol then G.Name "True", G.Name "False"
               else G.Name "False", G.Name "True" in
             Simplify.constructor_case tests yes no
         | None -> G.Infix (op, l, r))
      else G.Infix (op, l, r)
  | G.Apply (f, args) -> G.Apply (walk f, List.map walk args)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, walk t)
  | G.Tuple parts -> G.Tuple (List.map walk parts)
  | G.List parts -> G.List (List.map walk parts)
  | G.If (a, b, c) -> G.If (walk a, walk b, walk c)
  | G.Let (p, v, b) -> G.Let (p, walk v, walk b)
  | G.Bind (p, v, b) -> G.Bind (p, walk v, walk b)
  | G.Sequence (a, b) -> G.Sequence (walk a, walk b)
  | G.Case (s, arms) -> G.Case (walk s, List.map (fun (p, b) -> p, walk b) (Simplify.reachable_arms arms))
  | G.Ascription (t, typ) -> G.Ascription (walk t, typ)
  | G.Subrange (a, b, c) -> G.Subrange (walk a, walk b, walk c)
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (walk a, walk b, walk c, walk d)
  | G.Bit_read (a, b) -> G.Bit_read (walk a, walk b)
  | G.Bit_update (a, b, c) -> G.Bit_update (walk a, walk b, walk c)
  | G.Update (a, b, c) -> G.Update (walk a, walk b, walk c)
  | G.Lambda (ps, b) -> G.Lambda (ps, walk b)
  | G.Interval (a, b, closed) -> G.Interval (walk a, walk b, closed)
  | G.Name _ | G.Library _ | G.Literal _ -> term

(* A computation that returns early: a body whose abrupt endings are
   returns or exceptions, which the function boundary makes its result or
   throws on. Each part that does not return keeps the function's
   exceptions as its own and is lifted into the body whole; the parts
   that return are sequenced and chosen between as they stand. The body
   is simplified as any other computation is ({!Simplify.simplify}) before
   its returns are found. *)
let escaping_body t ctx body =
  let term = constructor_comparisons (Simplify.simplify (t.computation { ctx with escaping = true } body)) in
  let rec returns = function
    | G.Library role -> role = "return_early"
    | G.Name _ | G.Literal _ -> false
    | G.Apply (f, arguments) -> returns f || List.exists returns arguments
    | G.Infix (_, l, r) | G.Sequence (l, r) -> returns l || returns r
    | G.Prefix (_, _, t) | G.Ascription (t, _) | G.Lambda (_, t) -> returns t
    | G.Tuple parts | G.List parts -> List.exists returns parts
    | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> List.exists returns [a; b; c]
    | G.Bit_read (a, b) -> List.exists returns [a; b]
    | G.Subrange_update (a, b, c, d) -> List.exists returns [a; b; c; d]
    | G.Interval (low, high, _) -> returns low || returns high
    | G.Let (_, v, body) | G.Bind (_, v, body) -> returns v || returns body
    | G.Case (s, arms) -> returns s || List.exists (fun (_, body) -> returns body) arms in
  let rec lift term =
    if not (returns term) then
      match term with
      | G.Apply (G.Library "pure", [_]) -> term
      | _ -> library "lift_exceptions" [term]
    else
      match term with
      | G.Apply (G.Library "return_early", [_]) -> term
      (* A return transfers immediately; its unreachable continuation would
         otherwise leave the discarded result type unconstrained. *)
      | G.Sequence ((G.Apply (G.Library "return_early", [_]) as returned), _)
      | G.Bind (_, (G.Apply (G.Library "return_early", [_]) as returned), _) -> returned
      | G.Bind (p, rhs, body) -> G.Bind (p, lift rhs, lift body)
      | G.Sequence (first, rest) -> G.Sequence (lift first, lift rest)
      | G.If (condition, yes, no) when not (returns condition) -> G.If (condition, lift yes, lift no)
      | G.Case (scrutinee, arms) when not (returns scrutinee) ->
          G.Case (scrutinee, List.map (fun (p, body) -> (p, lift body)) arms)
      | G.Let (p, v, body) when not (returns v) -> G.Let (p, v, lift body)
      | G.Apply (G.Library "when", [condition; body]) when not (returns condition) ->
          library "when" [condition; lift body]
      | G.Apply (G.Library "handle", [body; G.Lambda (parameters, G.Case (caught, arms))])
        when not (returns caught) ->
          let handler = G.Case (caught, List.map (fun (p, arm) -> (p, lift arm)) arms) in
          library "handle_exceptions" [lift body; G.Lambda (parameters, handler)]
      (* [for_each] is polymorphic in its abrupt result and propagates it
         between iterations, so its body can run in the escape computation. *)
      | G.Apply (G.Library "for_each", [indices; initial; G.Lambda (parameters, body)])
        when not (returns indices || returns initial) ->
          library "for_each" [indices; initial; G.Lambda (parameters, lift body)]
      (* The measured loops likewise propagate abrupt results from both
         the condition and the body. Their initial value and measure are
         pure, while both computations must use the escape result type. *)
      | G.Apply (G.Library (("while_loop" | "until_loop") as role),
                 [initial; measure; G.Lambda (condition_parameters, condition); G.Lambda (body_parameters, body)])
        when not (returns initial || returns measure) ->
          library role [initial; measure; G.Lambda (condition_parameters, lift condition); G.Lambda (body_parameters, lift body)]
      | G.Apply (G.Library (("partial while" | "partial until") as role),
                 [initial; G.Lambda (condition_parameters, condition); G.Lambda (body_parameters, body)])
        when not (returns initial) ->
          library role [initial; G.Lambda (condition_parameters, lift condition); G.Lambda (body_parameters, lift body)]
      | G.Apply (G.Library role, _) -> unsupported "an early return within a computation of %s" (Library.text role)
      | G.Apply (G.Name f, _) -> unsupported "an early return within an argument of %s" (unmarked f)
      | _ -> unsupported "an early return within a value" in
  library "function_body" [lift term]
