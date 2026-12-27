(* The simplification of translated Graded terms; see the interface. *)

module G = Graded
open Library_terms

(* The number of free occurrences of a name in a term. *)
let rec occurrences name term =
  let rec binds = function
    | G.Variable x -> x = name
    | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern -> false
    | G.List_cons_pattern (head, tail) -> binds head || binds tail
    | G.Tuple_pattern parts | G.Constructor_pattern (_, parts) -> List.exists binds parts
    | G.Alternatives choices -> (match choices with first :: _ -> binds first | [] -> false) in
  let count = occurrences name in
  match term with
  | G.Name x -> if x = name then 1 else 0
  | G.Library _ | G.Literal _ -> 0
  | G.Apply (f, arguments) -> List.fold_left (fun n a -> n + count a) (count f) arguments
  | G.Infix (_, l, r) | G.Sequence (l, r) -> count l + count r
  | G.Prefix (_, _, t) | G.Ascription (t, _) -> count t
  | G.Tuple parts | G.List parts -> List.fold_left (fun n a -> n + count a) 0 parts
  | G.If (c, y, n) -> count c + count y + count n
  | G.Subrange (a, b, c) | G.Update (a, b, c) -> count a + count b + count c
  | G.Subrange_update (a, b, c, d) -> count a + count b + count c + count d
  | G.Bit_update (a, b, c) -> count a + count b + count c
  | G.Bit_read (a, b) -> count a + count b
  | G.Let (p, v, body) | G.Bind (p, v, body) -> count v + if binds p then 0 else count body
  | G.Case (scrutinee, arms) ->
      List.fold_left (fun n (p, body) -> n + if binds p then 0 else count body) (count scrutinee) arms
  | G.Lambda (parameters, body) -> if List.exists binds parameters then 0 else count body
  | G.Interval (low, high, _) -> count low + count high

(* The free occurrences of a name in a term. *)
let rec substitute name replacement term =
  let go = substitute name replacement in
  match term with
  | G.Name x when x = name -> replacement
  | G.Name _ | G.Library _ | G.Literal _ -> term
  | G.Apply (f, arguments) -> G.Apply (go f, List.map go arguments)
  | G.Infix (op, l, r) -> G.Infix (op, go l, go r)
  | G.Sequence (l, r) -> G.Sequence (go l, go r)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, go t)
  | G.Ascription (t, typ) -> G.Ascription (go t, typ)
  | G.Tuple parts -> G.Tuple (List.map go parts)
  | G.List parts -> G.List (List.map go parts)
  | G.If (c, y, n) -> G.If (go c, go y, go n)
  | G.Subrange (a, b, c) -> G.Subrange (go a, go b, go c)
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (go a, go b, go c, go d)
  | G.Bit_read (a, b) -> G.Bit_read (go a, go b)
  | G.Bit_update (a, b, c) -> G.Bit_update (go a, go b, go c)
  | G.Update (a, b, c) -> G.Update (go a, go b, go c)
  | G.Interval (low, high, closed) -> G.Interval (go low, go high, closed)
  | G.Let _ | G.Bind _ | G.Case _ | G.Lambda _ -> term

(* Whether a binder in a term binds a name. *)
let rec rebinds name term =
  let go = rebinds name in
  let rec binds = function
    | G.Variable x -> x = name
    | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern -> false
    | G.List_cons_pattern (head, tail) -> binds head || binds tail
    | G.Tuple_pattern parts | G.Constructor_pattern (_, parts) | G.Alternatives parts -> List.exists binds parts in
  match term with
  | G.Name _ | G.Library _ | G.Literal _ -> false
  | G.Apply (f, arguments) -> go f || List.exists go arguments
  | G.Infix (_, l, r) | G.Sequence (l, r) -> go l || go r
  | G.Prefix (_, _, t) | G.Ascription (t, _) -> go t
  | G.Tuple parts | G.List parts -> List.exists go parts
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c) | G.Update (a, b, c) -> go a || go b || go c
  | G.Bit_read (a, b) -> go a || go b
  | G.Subrange_update (a, b, c, d) -> go a || go b || go c || go d
  | G.Interval (low, high, _) -> go low || go high
  | G.Let (p, v, body) | G.Bind (p, v, body) -> binds p || go v || go body
  | G.Case (scrutinee, arms) -> go scrutinee || List.exists (fun (p, body) -> binds p || go body) arms
  | G.Lambda (parameters, body) -> List.exists binds parameters || go body

(* A term that no binder of a body can capture: a literal, a truth value,
   or a variable that the body does not bind again. *)
let closed_in body = function
  | G.Literal _ | G.Ascription (G.Literal _, _) -> true
  | G.Name _ as value when truth_value value <> None -> true
  | G.Name y -> not (rebinds y body)
  | _ -> false

(* A term with another for a variable, under the binders that do not
   bind the variable as well, when no binder captures it. *)
let rec substitute_closed name replacement term =
  let go = substitute_closed name replacement in
  let rec binds = function
    | G.Variable x -> x = name
    | G.Wildcard | G.Literal_pattern _ | G.List_nil_pattern -> false
    | G.List_cons_pattern (head, tail) -> binds head || binds tail
    | G.Tuple_pattern parts | G.Constructor_pattern (_, parts) | G.Alternatives parts -> List.exists binds parts in
  match term with
  | G.Name x when x = name -> replacement
  | G.Name _ | G.Library _ | G.Literal _ -> term
  | G.Apply (f, arguments) -> G.Apply (go f, List.map go arguments)
  | G.Infix (op, l, r) -> G.Infix (op, go l, go r)
  | G.Sequence (l, r) -> G.Sequence (go l, go r)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, go t)
  | G.Ascription (t, typ) -> G.Ascription (go t, typ)
  | G.Tuple parts -> G.Tuple (List.map go parts)
  | G.List parts -> G.List (List.map go parts)
  | G.If (c, y, n) -> G.If (go c, go y, go n)
  | G.Subrange (a, b, c) -> G.Subrange (go a, go b, go c)
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (go a, go b, go c, go d)
  | G.Bit_read (a, b) -> G.Bit_read (go a, go b)
  | G.Bit_update (a, b, c) -> G.Bit_update (go a, go b, go c)
  | G.Update (a, b, c) -> G.Update (go a, go b, go c)
  | G.Interval (low, high, closed) -> G.Interval (go low, go high, closed)
  | G.Let (p, v, body) -> G.Let (p, go v, if binds p then body else go body)
  | G.Bind (p, v, body) -> G.Bind (p, go v, if binds p then body else go body)
  | G.Case (scrutinee, arms) -> G.Case (go scrutinee, List.map (fun (p, body) -> (p, if binds p then body else go body)) arms)
  | G.Lambda (parameters, body) -> if List.exists binds parameters then term else G.Lambda (parameters, go body)

let pattern_names = G.pattern_names

(* Whether a term written in a body would mean what it means outside it:
   no binder of the body binds a name it uses. *)
let uncaptured_in body term = not (List.exists (fun y -> rebinds y body) (G.free_names term))

(* Whether a pattern binds a name that occurs in a term. *)
let captures p term = List.exists (fun x -> occurrences x term > 0) (pattern_names p)

(* A choice between abrupt endings cannot run a continuation. For a case
   require a catch-all so that every value chooses an arm. *)
let rec abruptly_ends = function
  | G.Apply (G.Library ("throw" | "fail"), _) -> true
  | G.If (_, yes, no) -> abruptly_ends yes && abruptly_ends no
  | G.Case (_, arms) ->
      (match List.rev arms with
       | ((G.Variable _ | G.Wildcard), _) :: _ ->
           List.for_all (fun (_, arm) -> abruptly_ends arm) arms
       | _ -> false)
  | G.Bind (_, _, body) | G.Let (_, _, body) | G.Sequence (_, body) -> abruptly_ends body
  | _ -> false

(* The statements of [first ≫ rest], brought to one level: the
   computation [(let x ← m in a) ≫ b] is [let x ← m in a ≫ b] when [b]
   does not use another [x], and [≫] is associative. Consecutive
   assertions are one assertion of their conjunction. Register reads keep
   their order relative to assertions. *)
let rec sequence first rest =
  let rec composed = function
    | G.Infix (op, f, g) when op.G.symbol = G.composition.G.symbol -> composed f @ composed g
    | f -> [f] in
  (* [modify_register l f ≫ modify_register l g] is
     [modify_register l (g ∘ f)], one update of the register; two
     updates written as functions [λy. b] and [λx. a] that use their
     variables once are the one function [λx. b[y := a]]. *)
  let then_apply g f =
    match (g, f) with
    | G.Lambda ([G.Variable y], b), G.Lambda ([G.Variable x], a)
      when occurrences y b = 1 && (x = y || occurrences x b = 0)
           && occurrences y (substitute y (G.Literal "()") b) = 0 ->
        G.Lambda ([G.Variable x], substitute y a b)
    | _ -> infix "compose" G.composition g f in
  let merged lens f g =
    let parts = composed g @ composed f in
    let chain = match List.rev parts with last :: earlier -> List.fold_left (fun r t -> then_apply t r) last earlier | [] -> f in
    G.Apply (G.Library "modify_register", [lens; chain]) in
  match (first, rest) with
  | G.Apply (G.Library "pure", [G.Literal "()"]), _ -> rest
  (* Nothing runs after a computation that throws or fails, whose result
     type the rest would otherwise leave unfixed. *)
  | first, _ when abruptly_ends first -> first
  | G.Sequence (a, b), _ -> sequence a (sequence b rest)
  | G.Apply (G.Library "modify_register", [l; f]), G.Apply (G.Library "modify_register", [l'; g]) when l = l' -> merged l f g
  | G.Apply (G.Library "modify_register", [l; f]), G.Sequence (G.Apply (G.Library "modify_register", [l'; g]), after) when l = l' ->
      sequence (merged l f g) after
  | G.Bind (p, m, body), _ when not (captures p rest) -> modification (G.Bind (p, m, sequence body rest))
  | G.Let (p, v, body), _ when not (captures p rest) -> G.Let (p, v, sequence body rest)
  | G.Apply (G.Library "assert", [a]), G.Apply (G.Library "assert", [b]) -> G.Apply (G.Library "assert", [both a b])
  | G.Apply (G.Library "assert", [a]), G.Sequence (G.Apply (G.Library "assert", [b]), after) ->
      sequence (G.Apply (G.Library "assert", [both a b])) after
  | _ -> G.Sequence (first, rest)

(* A register read and a write back of a function of its value, as Sail
   writes an assignment to a field of a register: [let v ← read_register l
   in write_register l t] is [modify_register l (λv. t)], which is how
   [modify_register] is defined, and [λv. f v] is [f]. The modification
   then merges with the modifications of the register after it. *)
and modification term =
  let update v value =
    match value with
    | G.Apply ((G.Name _ as f), arguments) when List.nth_opt (List.rev arguments) 0 = Some (G.Name v) ->
        let earlier = List.rev (List.tl (List.rev arguments)) in
        let f' = if earlier = [] then f else G.Apply (f, earlier) in
        if occurrences v f' = 0 then f' else G.Lambda ([G.Variable v], value)
    | _ -> G.Lambda ([G.Variable v], value) in
  let modify lens v value = G.Apply (G.Library "modify_register", [lens; update v value]) in
  (* A write of the value read back unchanged is left as it is. *)
  let changes v value = occurrences v value > 0 && value <> G.Name v in
  match term with
  | G.Bind (G.Variable v, G.Apply (G.Library "read_register", [l]), G.Apply (G.Library "write_register", [l'; value]))
    when l = l' && changes v value ->
      modify l v value
  | G.Bind (G.Variable v, G.Apply (G.Library "read_register", [l]),
            G.Sequence (G.Apply (G.Library "write_register", [l'; value]), after))
    when l = l' && changes v value && occurrences v after = 0 ->
      sequence (modify l v value) after
  | _ -> term


(* A slice of a word literal, as a literal: Sail's assignment
   [(PSTATE.D @ PSTATE.A) = 0b11] sets each field to its digit. *)
let literal_slice text high low =
  match (literal_digits text, int_of_string_opt high, int_of_string_opt low) with
  | Some digits, Some high, Some low when low >= 0 && high >= low && high < String.length digits ->
      let n = String.length digits in
      Some (bits_literal (String.sub digits (n - 1 - high) (high - low + 1)))
  | _ -> None

(* A comparison of a term with a constructor, or a [||] chain of them: the
   term and the constructors. Data types without a derived equality need
   case analysis; enumeration comparisons retain their equality notation. *)
let constructor_tests term =
  let rec disjuncts = function
    | G.Infix (op, l, r) when op.G.symbol = G.disjunction.G.symbol -> disjuncts l @ disjuncts r
    | other -> [other] in
  let test = function
    | G.Infix (op, s, G.Name c) when op.G.symbol = G.equal.G.symbol && Naming.is_constructor c
        && not (Types.constructor_has_equality c) -> Some (s, c)
    | G.Infix (op, G.Name c, s) when op.G.symbol = G.equal.G.symbol && Naming.is_constructor c
        && not (Types.constructor_has_equality c) -> Some (s, c)
    | _ -> None in
  match List.map test (disjuncts term) with
  | (Some (s, _) :: _) as tests when List.for_all (function Some (s', _) -> s' = s | None -> false) tests ->
      Some (s, List.filter_map (Option.map (fun (_, c) -> G.Constructor_pattern (c, []))) tests)
  | _ -> None

(* A one-digit subrange [x[i : i]], ascribed or not: the word and the
   position of the digit, which the bit read [x[i]] reads as a truth value. *)
let digit_read = function
  | G.Subrange (word, i, i') | G.Ascription (G.Subrange (word, i, i'), _) when i = i' -> Some (word, i)
  | _ -> None

let bit_read (word, i) = use "bit read"; G.Bit_read (word, i)

let unascribed = function G.Ascription (t, _) -> t | t -> t

(* The case analysis that chooses [yes] for the constructors and [no] for
   every other value. *)
let constructor_case (scrutinee, constructors) yes no =
  G.Case (scrutinee, [(G.Alternatives constructors, yes); (G.Wildcard, no)])

(* Consecutive arms with the same body and patterns that bind nothing are
   one arm of alternatives. *)
let merge_arms arms =
  let simple p = pattern_names p = [] in
  let choices = function G.Alternatives ps -> ps | p -> [p] in
  let rec go = function
    | (p, body) :: (q, body') :: rest when body = body' && simple p && simple q && q <> G.Wildcard ->
        go ((G.Alternatives (choices p @ choices q), body) :: rest)
    | arm :: rest -> arm :: go rest
    | [] -> [] in
  go arms

(* Sail's rewrites can leave fallback clauses after a catch-all. *)
let rec catches_all = function
  | G.Wildcard | G.Variable _ -> true
  | G.Tuple_pattern parts -> List.for_all catches_all parts
  | _ -> false

let rec reachable_arms = function
  | ((pattern, _) as arm) :: _ when catches_all pattern -> [arm]
  | arm :: rest -> arm :: reachable_arms rest
  | [] -> []

(* The conjuncts of a [&&] chain. *)
let rec conjuncts = function
  | G.Infix (op, l, r) when op.G.symbol = G.conjunction.G.symbol -> conjuncts l @ conjuncts r
  | other -> [other]

let rec conjoin_all = function [] -> truth true | [t] -> t | t :: rest -> both t (conjoin_all rest)

(* Alternatives over the same tests share them: [a && b || a && c] is
   [a && (b || c)]. *)
let factor_disjunction term =
  let rec disjuncts = function
    | G.Infix (op, l, r) when op.G.symbol = G.disjunction.G.symbol -> disjuncts l @ disjuncts r
    | other -> [other] in
  let alternatives = List.map conjuncts (disjuncts term) in
  (* The leading conjuncts that every alternative has, leaving each at
     least one of its own. *)
  let rec shared alternatives =
    match alternatives with
    | (t :: _) :: _ when List.for_all (function x :: _ :: _ -> x = t | _ -> false) alternatives ->
        t :: shared (List.map List.tl alternatives)
    | _ -> [] in
  match alternatives with
  | _ :: _ :: _ ->
      (match shared alternatives with
       | [] -> term
       | common ->
           let n = List.length common in
           let rest c = conjoin_all (List.filteri (fun i _ -> i >= n) c) in
           let choices = List.map rest alternatives in
           let disjunction =
             match List.rev choices with
             | last :: earlier -> List.fold_left (fun r t -> either t r) last earlier
             | [] -> term in
           conjoin_all (common @ [disjunction]))
  | _ -> term

(* The comparisons of one term with constructors that a test makes, as a
   [||] chain or as the case analysis it becomes. *)
let tests_of = function
  | G.Case (s, [(G.Alternatives cs, yes); (G.Wildcard, no)])
    when truth_value yes = Some true && truth_value no = Some false -> Some (s, cs)
  | term -> constructor_tests term

let negated_tests = function
  | G.Apply (G.Library "notb", [t]) -> tests_of t
  | G.Case (s, [(G.Alternatives cs, yes); (G.Wildcard, no)])
    when truth_value yes = Some false && truth_value no = Some true -> Some (s, cs)
  | _ -> None

let unit_result = G.Apply (G.Library "pure", [G.Literal "()"])

(* When every arm leaves a component of a tuple untouched, matching on
   that component is redundant. A binder with the scrutinee's own name
   gives the arm exactly the value already in scope. *)
let tuple_case scrutinee arms =
  match scrutinee with
  | G.Tuple components when List.length components > 1 && arms <> [] ->
      let row = function
        | G.Tuple_pattern patterns when List.length patterns = List.length components -> Some patterns
        | G.Wildcard -> Some (List.map (fun _ -> G.Wildcard) components)
        | _ -> None in
      let rows = List.map (fun (pattern, _) -> row pattern) arms in
      if List.exists Option.is_none rows then None else
      let rows = List.map Option.get rows in
      let untouched component = function
        | G.Wildcard -> true
        | G.Variable name -> component = G.Name name
        | _ -> false in
      let removed = List.mapi (fun i component ->
        List.for_all (fun patterns -> untouched component (List.nth patterns i)) rows) components in
      let remaining parts = List.filteri (fun i _ -> not (List.nth removed i)) parts in
      if not (List.exists Fun.id removed) then None else
      let pattern = function [] -> G.Wildcard | [single] -> single | parts -> G.Tuple_pattern parts in
      let kept = match remaining components with [single] -> single | parts -> G.Tuple parts in
      Some (kept, List.map2 (fun row (_, body) -> pattern (remaining row), body) rows arms)
  | _ -> None

(* A pure [let] whose body is a tuple that uses the bound variable once
   is written as the tuple itself: Sail's assignments in the branches of a
   conditional become [if c then (1, NOT x) else (0, x)]. A [let] or a
   binding whose body only returns the bound variable is its value. A
   test of a term against several constructors is a
   case analysis with alternatives, and arms with the same body are
   merged. *)
(* Two terms that differ in one place only, where one has [True] and the
   other [False]: the first with the hole [hole] in that place, and
   whether it has [True] there. Binders are not entered, so that the test
   put in the hole cannot be captured. *)
type truth_difference = Same | Differs of G.term * bool | Unrelated

let hole = G.Name "\000"

let rec truth_difference y n =
  let children ys ns rebuild =
    if List.length ys <> List.length ns then Unrelated
    else
      let rec go before = function
        | [], [] -> Same
        | y :: ys, n :: ns ->
            (match truth_difference y n with
             | Same -> go (y :: before) (ys, ns)
             | Differs (holed, positive) when List.for_all2 ( = ) ys ns ->
                 Differs (rebuild (List.rev_append before (holed :: ys)), positive)
             | Differs _ | Unrelated -> Unrelated)
        | _ -> Unrelated in
      go [] (ys, ns) in
  if y = n then Same
  else
    match (y, n) with
    | G.Name _, G.Name _ when truth_value y <> None && truth_value n = Option.map not (truth_value y) ->
        Differs (hole, Option.get (truth_value y))
    | G.Apply (f, ys), G.Apply (g, ns) when f = g -> children ys ns (fun ts -> G.Apply (f, ts))
    | G.Infix (o, a, b), G.Infix (o', c, d) when o = o' ->
        children [a; b] [c; d] (function [l; r] -> G.Infix (o, l, r) | _ -> assert false)
    | G.Sequence (a, b), G.Sequence (c, d) ->
        children [a; b] [c; d] (function [l; r] -> G.Sequence (l, r) | _ -> assert false)
    | G.Tuple ys, G.Tuple ns -> children ys ns (fun ts -> G.Tuple ts)
    | G.Ascription (a, t), G.Ascription (b, t') when t = t' -> children [a] [b] (fun ts -> G.Ascription (List.hd ts, t))
    | _ -> Unrelated

let rec fill term value =
  match term with
  | G.Name "\000" -> value
  | G.Apply (f, ts) -> G.Apply (f, List.map (fun t -> fill t value) ts)
  | G.Infix (o, a, b) -> G.Infix (o, fill a value, fill b value)
  | G.Sequence (a, b) -> G.Sequence (fill a value, fill b value)
  | G.Tuple ts -> G.Tuple (List.map (fun t -> fill t value) ts)
  | G.Ascription (t, typ) -> G.Ascription (fill t value, typ)
  | other -> other

(* A later read of the register [l] that [x] holds, read again with no
   effect between, as the name [x]: Sail reads a register once for each of
   its fields that an expression uses, as [HCR_EL2.E2H && HCR_EL2.TGE]
   does. [read_register l] is [let s ← get in pure (read l s)]
   (Language.Sail.Register), an observation of the state that changes
   nothing, so two consecutive reads supply one value to their
   continuation ([read_register_repeat]), and by the same definition a read
   of another register or a [let] between them changes nothing either. A
   read of another lens that a binder between could change, a call, a
   write, a branch or anything else between stops the search: each may
   change the state or the lens. *)
let rec reread x l term =
  let between p = not (List.mem x (pattern_names p)) && not (captures p l) in
  match term with
  | G.Bind (G.Variable y, G.Apply (G.Library "read_register", [l']), body) when l' = l && not (rebinds x body) ->
      reread x l (substitute_closed y (G.Name x) body)
  | G.Bind (p, (G.Apply (G.Library "read_register", [_]) as read), body) when between p ->
      G.Bind (p, read, reread x l body)
  | G.Bind (p, (G.Apply (G.Library "pure", [_]) as v), body) when between p -> G.Bind (p, v, reread x l body)
  | G.Let (p, v, body) when between p -> G.Let (p, v, reread x l body)
  | _ -> term

let rec simplify term =
  match term with
  | G.Let (G.Variable x, v, body) ->
      let v = simplify v and body = simplify body in
      (match body with
       | G.Name y when x = y -> v
       | _ when occurrences x body = 0 -> body
       | _ when closed_in body v && occurrences x body <= 1 ->
           (* A constant or another variable, used at most once, is
              written where it is used. *)
           simplify (substitute_closed x v body)
       | G.Tuple parts when occurrences x body = 1 && List.mem (G.Name x) parts && uncaptured_in body v ->
           (* The ascription may distinguish the widths of tuple members. *)
           substitute x v body
       | _ -> G.Let (G.Variable x, v, body))
  | G.Let ((G.Tuple_pattern parts as p), v, body) ->
      (* A tuple bound only to be returned is the value itself. *)
      let names = List.map (function G.Variable x -> Some (G.Name x) | _ -> None) parts in
      let v = simplify v and body = simplify body in
      if List.for_all Option.is_some names && body = G.Tuple (List.map Option.get names) then v else G.Let (p, v, body)
  | G.Let (G.Wildcard, v, body) when simplify v = G.Literal "()" ->
      (* [()] bound to no name leaves the body as it is. *)
      simplify body
  | G.Let (p, v, body) -> G.Let (p, simplify v, simplify body)
  | G.Bind (G.Variable x, m, G.Apply (G.Library "pure", [G.Name y])) when x = y -> simplify m
  | G.Bind (_, (G.Apply (G.Library ("throw" | "fail"), _) as abrupt), _) -> simplify abrupt
  | G.Bind (p, G.Apply (G.Library "pure", [v]), body) ->
      (* Binding a value is a [let]. *)
      use "let";
      simplify (G.Let (p, v, body))
  | G.Bind (G.Variable x, (G.Apply (G.Library "read_register", [l]) as read), body) ->
      modification (G.Bind (G.Variable x, read, simplify (reread x l body)))
  | G.Bind (p, v, body) -> modification (G.Bind (p, simplify v, simplify body))
  | G.Sequence (l, r) -> sequence (simplify l) (simplify r)
  | G.Apply (G.Library "when", [a; inner]) ->
      (* [when a (when b x)] is [when (a && b) x]. *)
      let a, inner =
        match simplify inner with
        | G.Apply (G.Library "when", [b; x]) -> (simplify (both a b), x)
        | inner -> (simplify a, inner) in
      (match (truth_value a, tests_of a, negated_tests a) with
       | Some true, _, _ -> inner
       | Some false, _, _ -> unit_result
       | _, Some tests, _ -> constructor_case tests inner unit_result
       | _, None, Some tests -> constructor_case tests unit_result inner
       | _, None, None -> G.Apply (G.Library "when", [a; inner]))
  | G.If (c, y, n) when truth_value (simplify c) <> None ->
      simplify (if truth_value (simplify c) = Some true then y else n)
  | G.If (c, y, n) ->
      let c = simplify c and y = simplify y and n = simplify n in
      (match (tests_of c, negated_tests c, truth_difference y n) with
       | Some tests, _, _ -> constructor_case tests y n
       | None, Some tests, _ -> constructor_case tests n y
       | None, None, Same -> y
       | None, None, Differs (holed, positive) ->
           (* [if c then f True else f False] is [f c]. *)
           fill holed (if positive then c else simplify (G.Apply (G.Library "notb", [c])))
       | None, None, Unrelated -> G.If (c, y, n))
  (* The one digit of a one-digit word is the word. *)
  | G.Ascription (G.Subrange ((G.Ascription (_, inner) as digit), G.Literal "0", G.Literal "0"), outer)
    when inner = outer && outer = Types.word_type "1" -> simplify digit
  | G.Ascription (G.Subrange (G.Literal text, G.Literal high, G.Literal low), _) ->
      (match literal_slice text high low with Some literal -> literal | None -> term)
  | G.Subrange (G.Literal text, G.Literal high, G.Literal low) when literal_slice text high low <> None ->
      Option.get (literal_slice text high low)
  | G.Apply (G.Library ("unsigned" | "of_nat"), [G.Literal text]) when literal_digits text <> None || int_of_string_opt text <> None ->
      (* A number written in hexadecimal or binary, as ASL writes
         [UInt(0x600)]. *)
      G.Literal text
  | G.Apply (G.Library "of_nat", [G.Apply (G.Library "unsigned", [G.Literal text])]) when literal_digits text <> None -> G.Literal text
  | G.Case (scrutinee, arms) ->
      let scrutinee = simplify scrutinee in
      (* A case of a constructor without arguments is the arm it chooses,
         when every arm before it is of another constructor. *)
      let rec chosen constructor = function
        | (G.Constructor_pattern (c, []), body) :: _ when c = constructor -> Some body
        | (G.Wildcard, body) :: _ -> Some body
        | (G.Constructor_pattern (c, _), _) :: rest when c <> constructor -> chosen constructor rest
        | _ -> None in
      (* The arms after one that matches every value are unreachable, as
         after the arm of a word pattern of wildcard digits, and a case
         whose first arm is a wildcard is that arm. *)
      let arms = reachable_arms arms in
      (match tuple_case scrutinee arms with
       | Some (scrutinee, arms) -> simplify (G.Case (scrutinee, arms))
       | None -> match scrutinee, arms with
       | G.Name constructor, arms when is_constructor constructor && chosen constructor arms <> None ->
           simplify (Option.get (chosen constructor arms))
       | _, [(G.Wildcard, body)] -> simplify body
       | _, arms ->
           match merge_arms (List.map (fun (p, t) -> (p, simplify t)) arms) with
           (* A test of a constructor without arguments of a type with an
              equality is that equality's test. *)
           | [(G.Constructor_pattern (c, []), yes); (G.Wildcard, no)]
             when truth_value yes <> None && truth_value no = Option.map not (truth_value yes)
                  && Types.constructor_has_equality c ->
               if truth_value yes = Some true then (use "equal"; G.Infix (G.equal, scrutinee, G.Name c))
               else (use "unequal"; G.Infix (G.unequal, scrutinee, G.Name c))
           | arms -> G.Case (scrutinee, arms))
  | G.Apply (f, arguments) ->
      (match (simplify f, List.map simplify arguments) with
       | G.Library "of_nat", [G.If (c, (G.Literal _ as y), (G.Literal _ as n))] -> G.If (c, y, n)
       | G.Library "of_nat", [G.Case (scrutinee, arms)]
         when List.for_all (function (_, G.Literal _) -> true | _ -> false) arms -> G.Case (scrutinee, arms)
       (* A digit read as a truth value. *)
       | G.Library "word_boolean", [G.Literal "1"] -> use "boolean"; truth true
       | G.Library "word_boolean", [G.Literal "0"] -> use "boolean"; truth false
       | G.Library "word_boolean", [G.Apply (G.Library "boolean_word", [b])] -> b
       | G.Library "word_boolean", [digit] when digit_read digit <> None -> bit_read (Option.get (digit_read digit))
       | G.Library "word_boolean", [G.Apply (G.Library "slice", [i; word])] -> bit_read (word, i)
       | G.Library "notb", [value] when truth_value value <> None -> truth (truth_value value = Some false)
       | G.Library "notb", [t] when tests_of t <> None ->
           let s, cs = Option.get (tests_of t) in
           constructor_case (s, cs) (truth false) (truth true)
       | f, arguments -> G.Apply (f, arguments))
  | G.Infix (op, _, _) when op.G.symbol = G.disjunction.G.symbol ->
      (* [||] is associative, so a chain is written without brackets; a
         chain of constructor tests is a case analysis, and alternatives
         share their common tests. *)
      let rec disjuncts = function
        | G.Infix (op', l, r) when op'.G.symbol = op.G.symbol -> disjuncts l @ disjuncts r
        | other -> [other] in
      let parts = List.filter (fun t -> truth_value t <> Some false) (List.map simplify (disjuncts term)) in
      if List.exists (fun t -> truth_value t = Some true) parts then truth true
      else if parts = [] then truth false
      else
      let chain = match List.rev parts with last :: earlier -> List.fold_left (fun r t -> G.Infix (op, t, r)) last earlier | [] -> term in
      (match constructor_tests chain with
       | Some tests -> constructor_case tests (truth true) (truth false)
       | None -> factor_disjunction chain)
  | G.Infix (op, _, _) when op.G.symbol = G.conjunction.G.symbol ->
      let rec parts = function
        | G.Infix (op', l, r) when op'.G.symbol = op.G.symbol -> parts l @ parts r
        | other -> [other] in
      let parts = List.filter (fun t -> truth_value t <> Some true) (List.concat_map (fun t -> conjuncts (simplify t)) (parts term)) in
      if List.exists (fun t -> truth_value t = Some false) parts then truth false else conjoin_all parts
  (* A one-digit subrange compared with a digit is the bit read, or its
     negation. *)
  | G.Infix (op, l, G.Literal ("1" | "0" as digit))
    when op.G.symbol = G.equal.G.symbol && digit_read (simplify l) <> None ->
      let read = bit_read (Option.get (digit_read (simplify l))) in
      if digit = "1" then read else negated read
  | G.Infix (op, l, r) when op.G.symbol = G.equal.G.symbol && constructor_tests term <> None ->
      constructor_case (Option.get (constructor_tests (G.Infix (op, simplify l, simplify r)))) (truth true) (truth false)
  | G.Infix (op, l, r) when op.G.symbol = G.unequal.G.symbol && constructor_tests (G.Infix (G.equal, l, r)) <> None ->
      constructor_case (Option.get (constructor_tests (G.Infix (G.equal, simplify l, simplify r)))) (truth false) (truth true)
  | G.Infix (op, l, r) -> G.Infix (op, simplify l, simplify r)
  | G.Prefix (symbol, level, t) -> G.Prefix (symbol, level, simplify t)
  | G.Subrange (a, b, c) -> G.Subrange (simplify a, simplify b, simplify c)
  (* A one-digit field written is the digit written, as a truth value. *)
  | G.Subrange_update (word, i, i', digit) when i = i' ->
      use "bit update";
      G.Bit_update (simplify word, simplify i, simplify (G.Apply (G.Library "word_boolean", [unascribed digit])))
  | G.Subrange_update (a, b, c, d) -> G.Subrange_update (simplify a, simplify b, simplify c, simplify d)
  | G.Bit_read (a, b) -> G.Bit_read (simplify a, simplify b)
  | G.Bit_update (a, b, c) -> G.Bit_update (simplify a, simplify b, simplify c)
  | G.Tuple parts -> G.Tuple (List.map simplify parts)
  | G.Ascription (t, typ) ->
      (match simplify t with
       | G.Ascription (_, inner) as same when inner = typ -> same
       | t -> G.Ascription (t, typ))
  | G.Lambda (parameters, body) -> G.Lambda (parameters, simplify body)
  | other -> other
