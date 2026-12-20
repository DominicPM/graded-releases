[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module Engine = Graded_solvers.Smt_engine
module Table = Engine.Logic.SMT.Terms.Table
module Operator = Engine.Logic.SMT.Terms.Operator
module Str = Engine.Logic.SMT.Strings.Theory.Operator

let refuse message = Refusal.refuse ("smt: " ^ message)

(* The laws of the reductions of slices, by role. *)
let laws =
  ["take_drop"; "append_nil"; "drop_length_bounded"; "length_append"; "length_take"; "length_take_le";
   "length_zero"]

(* The laws of first differences, by role, beyond those of slices. *)
let difference_laws = ["take_first_difference"; "first_difference_bound"; "first_difference_slices"]

let differences strings roles =
  match Reflective_strings.slices strings, Reflective_strings.first_difference strings with
  | None, _ -> Some "the strings interface binds no slices"
  | Some _, None -> Some "the strings interface binds no first difference"
  | Some _, Some _ -> String_replay.lacking strings roles

let missing strings ~node u =
  match[@warning "-4"] Reflective_strings.slices strings, Option.map (fun (node : Table.node) -> node.operator) (node u) with
  | None, _ -> Some "the strings interface binds no slices"
  | Some _, Some (Operator.Text Str.FirstDifference) -> differences strings (laws @ difference_laws)
  | Some _, Some (Operator.Text Str.At) -> String_replay.lacking strings ("drop_add" :: laws)
  | Some _, _ -> String_replay.lacking strings laws

let disequality_missing strings = differences strings ("first_difference_within" :: difference_laws)

(* The arity of a reduced operator, and the number of clauses of its
   reduction: four for a substring, the cut of a prefix and a character,
   the first of the cut for a suffix, and five for a first difference. *)
let shape = function[@warning "-4"]
  | Str.Substring -> Some (3, 4)
  | Str.Prefix | Str.At -> Some (2, 4)
  | Str.Suffix -> Some (2, 1)
  | Str.FirstDifference -> Some (2, 5)
  | _ -> None

let refusal ~node u k =
  match[@warning "-4"] node u with
  | None -> Some "a reduction names an absent node"
  | Some {Table.operator = Operator.Text operator; arguments; _} when Option.is_some (shape operator) ->
      (match shape operator, Graded_rational.natural_index k with
       | Some (arity, clauses), Some k when List.length arguments = arity && k < clauses -> None
       | _ -> Some "a reduction names a clause that the reduction of its operation does not have")
  | Some _ -> Some "a reduction of an operation other than a slice, a character or a first difference is not replayed"

(* A target that the facts do not rest on: when the hypothesis of its
   literal is one of theirs, a proof of it from the other literals' would
   rest on its own, so the clause is refuted instead. *)
let free ?target facts =
  Option.bind target (fun statement ->
      let hypothesis = Clause.hypothesis {Clause.sign = true; atom = statement} in
      if List.exists (fun fact -> List.exists (alpha_equal hypothesis) (hypotheses fact)) facts then None
      else Some statement)

let close ?target t what clause facts = String_replay.close ?target:(free ?target facts) t what clause facts

(* A slice of a word, [take n w] or [drop n w], by the interface's
   slicing. *)
type slice = Take of term * term | Drop of term * term

let slice t word =
  match Reflective_strings.slices (String_replay.interface t) with
  | None -> None
  | Some (take, drop) ->
      match Syntax.strip_applications word with
      | head, [n; w] when alpha_equal head take -> Some (Take (n, w))
      | head, [n; w] when alpha_equal head drop -> Some (Drop (n, w))
      | _ -> None

(* The lengths of the two slices of [w] at [n], stated linearly, so that
   the laws of the length's carrier need neither its truncated subtraction
   nor its minimum, which the goal need not register:
   [ℓ(w) = ℓ(take n w) + ℓ(drop n w)] ([take_drop], [length_append]),
   [ℓ(take n w) ≤ n] ([length_take_le]), [n ≤ ℓ(w) ⇒ ℓ(take n w) = n]
   ([length_take]) and [ℓ(w) ≤ n ⇒ ℓ(drop n w) = 0]
   ([drop_length_bounded], [length_zero]). *)
let cut t n w =
  let split = String_replay.at t "take_drop" ["n", n; "xs", w] in
  let prefix, suffix = match Syntax.strip_applications (Syntax.left_side (conclusion split)) with
    | _, [prefix; suffix] -> prefix, suffix
    | _ -> refuse "the strings interface's law take_drop does not append a prefix to a suffix" in
  let length = Reflective_strings.source_length (String_replay.interface t) in
  let whole = transitivity (application_congruence (reflexivity length) (Conversion.sym split))
      (String_replay.at t "length_append" ["xs", prefix; "ys", suffix]) in
  let emptied = String_replay.at t "drop_length_bounded" ["xs", w; "n", n] in
  let premise, _ = Syntax.destruct_implication (conclusion emptied) in
  let zero = String_replay.at t "length_zero" ["xs", suffix] in
  let vanishing = Logic.discharge premise
      (equality_modus_ponens (Conversion.sym zero) (Logic.modus_ponens emptied (Conversion.assumption premise))) in
  [whole; String_replay.at t "length_take_le" ["n", n; "xs", w]; String_replay.at t "length_take" ["k", n; "xs", w];
   vanishing]

(* The lengths of a word's slices, down its slices. *)
let rec measured t word =
  match slice t word with
  | Some (Take (n, w) | Drop (n, w)) -> cut t n w @ measured t w
  | None -> []

(* The words whose lengths a term names, added to those found. *)
let rec lengths t found term =
  match term with
  | Application (f, w, _) when alpha_equal f (Reflective_strings.source_length (String_replay.interface t)) ->
      lengths t (if List.exists (alpha_equal w) found then found else w :: found) w
  | Application (f, a, _) -> lengths t (lengths t found f) a
  | Abstraction (_, body, _) -> lengths t found body
  | Variable _ | Constant _ -> found

(* The word that a positive literal equates to the empty word, with the
   literal's atom: [w = ε], or [ε = w] as the table may hold the
   equation's node either way round. *)
let emptied t (literal : Clause.literal) =
  let empty = Reflective_strings.empty_word (String_replay.interface t) in
  if not (literal.sign && Syntax.is_equation literal.atom) then None
  else
    let a, b = Syntax.destruct_equation literal.atom in
    if alpha_equal b empty then Some (a, literal.atom)
    else if alpha_equal a empty then Some (b, literal.atom)
    else None

(* [¬(ℓ(w) = 0)] from the hypothesis [¬e] of the positive literal [e]
   that equates [w] to the empty word either way round, by
   [length_zero]. *)
let nonempty t (word, equation) =
  let law = String_replay.at t "length_zero" ["xs", word] in
  let measured, empty = Syntax.destruct_equation (conclusion law) in
  let equal = equality_modus_ponens law (Conversion.assumption measured) in
  let stated = if alpha_equal empty equation then equal else Conversion.sym equal in
  let denial = Conversion.assumption (Syntax.make_negation equation) in
  Logic.not_intro (Logic.discharge measured (Logic.modus_ponens (Logic.not_elim denial) stated))

(* Falsity from the hypotheses of a clause whose atoms are comparisons of
   lengths and counts and words equated to the empty word, by the
   carrier's laws from the lengths of the words' slices, each word that a
   positive literal equates to the empty word, either way round, having a
   length other than zero. *)
let bounded t ~arithmetic clause =
  let emptied = List.filter_map (emptied t) clause in
  let words = List.fold_left (fun found (literal : Clause.literal) -> lengths t found literal.atom)
      (List.map fst emptied) clause in
  arithmetic Syntax.falsity_term (List.map (nonempty t) emptied @ List.concat_map (measured t) words)

(* [⊢ w = take n w] when the carrier's laws prove [ℓ(w) ≤ n] from the
   lengths of [w]'s slices: [take n w ++ drop n w = w] ([take_drop]),
   whose suffix is empty ([drop_length_bounded]) and so drops out
   ([append_nil]). *)
let kept t ~arithmetic word count =
  let split = String_replay.at t "take_drop" ["n", count; "xs", word] in
  let append, prefix = match Syntax.strip_applications (Syntax.left_side (conclusion split)) with
    | append, [prefix; _] -> append, prefix
    | _ -> refuse "the strings interface's law take_drop does not append a prefix to a suffix" in
  let law = String_replay.at t "drop_length_bounded" ["xs", word; "n", count] in
  let premise, _ = Syntax.destruct_implication (conclusion law) in
  let emptied = Logic.modus_ponens law (arithmetic premise (measured t word)) in
  let appended = application_congruence (reflexivity (make_application (append, prefix))) emptied in
  transitivity (Conversion.sym split) (transitivity appended (String_replay.at t "append_nil" ["xs", prefix]))

(* The first clause of a substring [s], [[¬(0 ≤ i); ¬(i + 1 ≤ ℓ(x));
   ¬(1 ≤ n); s = take n (drop i x)]]: the denotation of [s] itself, apart
   from a suffix [drop i x], whose prefix of its word's length [kept] it. *)
let sliced ?target t ~arithmetic word clause =
  let whole = List.filter_map (fun (literal : Clause.literal) ->
      if not (literal.sign && Syntax.is_equation literal.atom) then None
      else
        let a, b = Syntax.destruct_equation literal.atom in
        match slice t b with
        | Some (Take (count, w)) when alpha_equal a word && alpha_equal w word -> Some (kept t ~arithmetic word count)
        | Some (Take _ | Drop _) | None -> None) clause in
  close ?target t "the first clause of a substring" clause (reflexivity word :: whole)

(* The first clause of the cut of [w] at [n], [[w = take n w ++ drop n w]],
   by [take_drop]. *)
let split ?target t word clause =
  match slice t word with
  | Some (Take (n, w) | Drop (n, w)) ->
      close ?target t "the first clause of a cut" clause
        [Conversion.sym (String_replay.at t "take_drop" ["n", n; "xs", w])]
  | None -> refuse "a cut names a node that is not a slice"

(* [p ++ a = p ++ b] from [a = b]. *)
let appended t prefix equation =
  application_congruence
    (reflexivity (make_application (Reflective_strings.source_append (String_replay.interface t), prefix))) equation

(* The first clause of a character [c = take 1 (drop i x)],
   [[¬(0 ≤ i); ¬(i + 1 ≤ ℓ(x)); x = take i x ++ (c ++ drop (i + 1) x)]]:
   [x] is cut at [i] and its suffix at one ([take_drop]), the rest of the
   suffix being the suffix of [x] at [i + 1] ([drop_add]). *)
let character ?target t word clause =
  match slice t word with
  | Some (Take (one, suffix)) ->
      (match slice t suffix with
       | Some (Drop (i, x)) ->
           let around = String_replay.at t "take_drop" ["n", i; "xs", x] in
           let prefix = match Syntax.strip_applications (Syntax.left_side (conclusion around)) with
             | _, [prefix; _] -> prefix
             | _ -> refuse "the strings interface's law take_drop does not append a prefix to a suffix" in
           let rest = transitivity (Conversion.sym (String_replay.at t "take_drop" ["n", one; "xs", suffix]))
               (appended t word (Conversion.sym (String_replay.at t "drop_add" ["m", i; "n", one; "xs", x]))) in
           close ?target t "the first clause of a character" clause
             [transitivity (Conversion.sym around) (appended t prefix rest)]
       | Some (Take _) | None -> refuse "a character is not a prefix of a suffix")
  | Some (Drop _) | None -> refuse "a character is not a prefix of a suffix"

(* The law of first differences that the interface binds to [role], at the
   words [u] and [w], the dictionaries of its class those that the
   interface's first difference applies. *)
let difference t role u w =
  let strings = String_replay.interface t in
  let dictionaries = match Reflective_strings.first_difference strings with
    | Some operation -> snd (Syntax.strip_applications operation)
    | None -> refuse "the strings interface binds no first difference" in
  let law = match Reflective_strings.law strings role with
    | Some law -> law
    | None -> refuse ("the strings interface binds no law " ^ role) in
  let binders, _ = Syntax.strip_forall (conclusion law) in
  let others = List.filter (fun name -> name <> "u" && name <> "w")
      (List.map (fun binder -> fst (Syntax.destruct_variable binder)) binders) in
  if List.compare_lengths others dictionaries <> 0 then
    refuse ("the strings interface's law " ^ role ^ " has other dictionaries than its first difference");
  String_replay.at t role (("u", u) :: ("w", w) :: List.combine others dictionaries)

(* The two words of a first difference. *)
let words term =
  match List.rev (snd (Syntax.strip_applications term)) with
  | w :: u :: _ -> u, w
  | _ -> refuse "a first difference does not compare two words"

(* [take 1 (drop d u) ≠ take 1 (drop d w)] at the first difference [d] of
   [u] and [w] ([first_difference_slices]), from proofs of its premises
   [d < ℓ(u)] and [d < ℓ(w)]. *)
let parted t u w first second =
  let law = difference t "first_difference_slices" u w in
  let left, rest = Syntax.destruct_implication (conclusion law) in
  let right, _ = Syntax.destruct_implication rest in
  Logic.modus_ponens (Logic.modus_ponens law (first left)) (second right)

(* The clauses of a first difference [d] of [x] and [y]: [[0 ≤ d]] by the
   carrier's laws, [[d ≤ ℓ(x)]] and [[d ≤ ℓ(y)]] by
   [first_difference_bound], [[take d x = take d y]] by
   [take_first_difference], and [[d = ℓ(x); d = ℓ(y); ¬(c = c')]], for the
   characters [c] and [c'] of [x] and [y] at [d], by
   [first_difference_slices], whose premises the carrier's laws prove from
   the bound and the clause's [d ≠ ℓ(x)] and [d ≠ ℓ(y)]. *)
let differ ?target t ~arithmetic term k clause =
  let x, y = words term in
  let bound () = difference t "first_difference_bound" x y in
  match k with
  | 0 -> bounded t ~arithmetic clause
  | 1 | 2 -> arithmetic Syntax.falsity_term [bound ()]
  | 3 -> close ?target t "the agreement before a first difference" clause [difference t "take_first_difference" x y]
  | _ ->
      let below statement = arithmetic statement [bound ()] in
      close ?target t "the parting at a first difference" clause [parted t x y below below]

let reduce ?target t ~arithmetic ~term ~node u k clause =
  let u = Smt_terms.index u in
  match[@warning "-4"] (node u).Table.operator, Graded_rational.natural_index k with
  | Operator.Text Str.Substring, Some 0 -> sliced ?target t ~arithmetic (term u) clause
  | Operator.Text (Str.Prefix | Str.Suffix), Some 0 -> split ?target t (term u) clause
  | Operator.Text Str.At, Some 0 -> character ?target t (term u) clause
  | Operator.Text (Str.Substring | Str.Prefix | Str.At), Some (1 | 2 | 3) -> bounded t ~arithmetic clause
  | Operator.Text Str.FirstDifference, Some (0 | 1 | 2 | 3 | 4 as k) -> differ ?target t ~arithmetic (term u) k clause
  | _ -> refuse "a reduction names no clause of the reduction of its operation"

let disequality ?target t ~arithmetic ~term x y clause =
  let x = term (Smt_terms.index x) and y = term (Smt_terms.index y) in
  let within = difference t "first_difference_within" x y in
  let apart, rest = Syntax.destruct_implication (conclusion within) in
  let same, _ = Syntax.destruct_implication rest in
  let inside = Logic.modus_ponens (Logic.modus_ponens within (Conversion.assumption apart))
      (Conversion.assumption same) in
  close ?target t "the clause of a disequality" clause
    [parted t x y (fun _ -> inside) (fun statement -> arithmetic statement [inside])]
