(** Replay of the SMT engine's string reductions, and of the disequality
    lemma whose witnesses they reduce, at the source words.

    Quotation reads a source [take n s] as the substring [Substring [s; 0; n]]
    and [drop n s] as [Substring [s; n; ℓ(s)]], and the reduction of a
    substring names the cuts [Prefix] and [Suffix] that the engine
    introduces, which {!Smt_terms} denotes as [take] and [drop]. The
    disequality lemma of two words names the character [At] of each at
    their first difference [FirstDifference], which {!Smt_terms} denotes as
    [take 1 (drop d x)] and by the interface's first difference. The
    reduction of such a node replays at the source words its terms denote,
    lengths and counts being naturals:
    - the first clause of a substring [s = str.substr(x, i, n)],
      [[¬(0 ≤ i); ¬(i + 1 ≤ ℓ(x)); ¬(1 ≤ n); s = take n (drop i x)]], is
      the denotation of [s] itself, a suffix [drop i x] being its prefix of
      its word's length ([take_drop], [drop_length_bounded],
      [append_nil]);
    - its other clauses, [[0 ≤ i; s = ε]], [[i + 1 ≤ ℓ(x); s = ε]] and
      [[1 ≤ n; s = ε]], the clauses of the lengths of a cut's prefix
      [p = take n w], [[¬(n ≤ 0); ℓ(p) = 0]],
      [[¬(0 ≤ n); ¬(n ≤ ℓ(w)); ℓ(p) = n]] and [[¬(ℓ(w) ≤ n); ℓ(p) = ℓ(w)]],
      and those of a character [c] of [x] at [i] but the first,
      [[¬(0 ≤ i); ¬(i + 1 ≤ ℓ(x)); ℓ(c) = 1]], [[0 ≤ i; c = ε]] and
      [[i + 1 ≤ ℓ(x); c = ε]], are refuted by the laws of the length's
      carrier from the lengths of the slices, stated linearly so that those
      laws need neither the carrier's truncated subtraction nor its
      minimum: the lengths of the two slices of a word at a count add up to
      its length ([take_drop], [length_append]), the prefix is no longer
      than the count ([length_take_le]) and as long as it when the word is
      long enough ([length_take]), and the suffix is empty when the word is
      not ([drop_length_bounded]); a word equated to the empty word has a
      length other than zero ([length_zero]);
    - the first clause of a cut of [w] at [n], [[w = take n w ++ drop n w]],
      is [take_drop];
    - the first clause of a character,
      [[¬(0 ≤ i); ¬(i + 1 ≤ ℓ(x)); x = take i x ++ (c ++ drop (i + 1) x)]],
      cuts [x] at [i] and its suffix at one ([take_drop]), the rest being
      the suffix at [i + 1] ([drop_add]);
    - the clauses of a first difference [d] of [x] and [y], [[0 ≤ d]],
      [[d ≤ ℓ(x)]], [[d ≤ ℓ(y)]], [[take d x = take d y]] and
      [[d = ℓ(x); d = ℓ(y); ¬(c = c')]] for the characters [c] and [c'] of
      [x] and [y] at [d], are the carrier's laws, [first_difference_bound],
      [take_first_difference] and [first_difference_slices].
    The disequality lemma [[x = y; ¬(ℓ(x) = ℓ(y)); ¬(c = c')]] of the
    characters at the first difference is [first_difference_within] with
    [first_difference_slices].

    The laws are read by role from the strings interface
    ({!Reflective_strings.law}), named as their library statements name
    their variables; the laws of first differences are instantiated at the
    dictionaries of the interface's first difference
    ({!Reflective_strings.first_difference}). Every replay is at grade
    [I]. *)

open Kernel

val laws : string list
(** The roles of the laws that the replay of the reductions of slices
    reads. *)

val difference_laws : string list
(** The roles of the laws of first differences, beyond {!laws}, that the
    replay of the reductions of first differences reads. *)

val missing : Reflective_strings.t ->
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> string option
(** [missing strings ~node u] is why an interface cannot replay the
    reduction of the node [u], if it cannot: it binds no slices or no
    memberships, or not every law of {!laws}; for a character, not
    [drop_add] either; and for a first difference, no first difference or
    not every law of {!difference_laws}. *)

val disequality_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay the disequality lemma, if it cannot: it
    binds no slices, no memberships or no first difference, or not
    [first_difference_within] and every law of {!difference_laws}. *)

val refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> Graded_rational.natural -> string option
(** [refusal ~node u k] is why the [k]-th clause of the reduction of the
    node [u] is not replayed, read from the nodes alone: [u] is absent,
    applies a string operation other than a substring, a prefix, a suffix,
    a character or a first difference, or has no [k]-th clause. The engine
    never sends such a reduction: quotation reads no other operation, and
    the engine's reductions add none. *)

val reduce : ?target:term -> String_replay.t -> arithmetic:(term -> thm list -> thm) -> term:(int -> term) ->
  node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_rational.natural -> Graded_rational.natural -> Clause.literal list -> thm
(** [reduce ?target t ~arithmetic ~term ~node u k clause] proves falsity
    from the hypotheses of [clause], the [k]-th clause of the reduction of
    the node [u], unless {!refusal} names it; given a [target], the atom of
    a positive literal of a clause that the laws close, it proves the
    target from the hypotheses of the other literals instead where they do
    and the laws' instances do not rest on the target's own hypothesis.
    [arithmetic statement facts] proves [statement] from the hypotheses of
    [clause] and the [facts] by the laws of the length's carrier, and
    [term] and [node] read the extended table. A clause of another shape
    is refused. *)

val disequality : ?target:term -> String_replay.t -> arithmetic:(term -> thm list -> thm) -> term:(int -> term) ->
  Graded_rational.natural -> Graded_rational.natural -> Clause.literal list -> thm
(** [disequality ?target t ~arithmetic ~term x y clause] proves falsity
    from the hypotheses of the clause of the disequality lemma of the nodes
    [x] and [y], or its target as {!reduce} does: the words differ, by the
    clause's [¬(x = y)], and have one length, so their first difference lies
    within both ([first_difference_within] and the carrier's laws), and
    their characters there differ ([first_difference_slices]). A clause of
    another shape is refused. *)
