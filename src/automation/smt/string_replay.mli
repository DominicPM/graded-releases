(** Replay of the SMT engine's string lemmas at the source words.

    A string lemma's clause names memberships of words in the languages of
    expressions at the strings interface's coding, as {!Smt_terms} quotes
    and denotes them. Its replay instantiates a membership law that the
    interface binds, at the terms of the clause's nodes, and closes the
    clause from it by intuitionistic search, every statement first
    computed, under binders as well, apart from the memberships themselves:
    the expressions, the coding, the numbers and the closed words within
    them, and so the classes of letters and derivatives that the engine
    computed when it chose the clause. Nothing the engine computed is
    trusted: each law is a library theorem and each computation a kernel
    one.

    The laws are read by role from the interface ({!Reflective_strings.law}),
    named as their library statements name their variables:
    - [empty_language], [epsilon_language] and [no_characters_language]:
      no word is in the language of no word, only the empty word in that of
      the empty word, and no word in that of a class of no codes;
    - [characters_letters_language], [interval_halves_language],
      [interval_point_language] with [char_of_code], and
      [characters_append_language]: classes of letters;
    - [derivatives_cover_word] with [regex_language_word_over] and
      [pair_injective], [derivatives_step_word] and [nullable_language]:
      derivatives;
    - [concat_drop_agree], [reverse_concat], [append_nil], [map_append],
      [reverse_map], [code_char_of], [loop_member] and [unicode_language]:
      a word that meets itself again after a literal word, read through the
      codes of its letters;
    - [length_append] and [length_zero]: lengths, whose arithmetic clauses
      the laws of the length's carrier refute from these laws' instances;
    - [accepts_language]: the membership of a literal word, which the
      matcher of the expression decides.

    Every replay is at grade [I]. *)

open Kernel

type t
(** The string replay of one certificate: the interface, the goal's context
    and bound, and the computation shared by its leaves. *)

type exclusion =
  | Shape of string
      (** A clause of a shape that the engine never sends, as the reason
          names: a defect of the engine rather than of replay. *)
  | Alphabet of string
      (** A clause that holds of the words of SMT-LIB's alphabet but not of
          every source word, which may hold a character beyond U+2FFFF that
          no class holds: its replay needs a fact the goal lacks, an
          asserted membership that puts the word over the alphabet. *)
(** Why a predicate excludes a string clause from replay, read from the
    nodes alone. *)

val laws : string list
(** The roles of the membership laws that replay reads. *)

val missing : Reflective_strings.t -> string option
(** Why an interface cannot replay unfoldings, if it cannot: it binds no
    memberships, or not every law of {!laws}. *)

val loop_laws : string list
(** The roles of the laws that the replay of loops reads. *)

val loop_missing :
  Reflective_strings.t -> constructors:(simple_type -> term list option) -> string option
(** Why an interface cannot replay loops, if it cannot: it binds no
    memberships, not every law of {!loop_laws}, or its words, letters and
    length other than as constants, or the side of [loop_member] is not a
    datatype of two constructors by [constructors]. *)

val alphabet_laws : string list
(** The roles of the laws, beyond {!laws}, that the replay of the first
    clause of a denied membership reads. *)

val unfolding_missing : Reflective_strings.t ->
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  truth:bool -> Graded_rational.natural -> Graded_rational.natural -> string option
(** [unfolding_missing strings ~node ~truth m k] is why an interface cannot
    replay the [k]-th clause of the unfolding of the membership node [m], or
    of its denial when not [truth], if it cannot: {!missing}, and for the
    first clause of a denied membership in a class or an expression other
    than the empty word, not every law of {!alphabet_laws} either. *)

val star_slice_laws : string list
(** The roles of the laws of the prefixes and suffixes of words of the stars
    of classes, [star_characters_take] and [star_characters_drop], that the
    replay of a slice of such a word reads. *)

val star_slice_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay the slices of words of the stars of
    classes, if it cannot: it binds no memberships, not every law of
    {!star_slice_laws}, or no slices. *)

val star_slice_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> Graded_rational.natural -> string option
(** [star_slice_refusal ~node m s] is why the clause of a slice [s] of the
    word of the membership node [m] is not replayed, read from the nodes
    alone: [m] is no membership in the star of a class of letters, or [s]
    is no application of [str.at] or [str.substr] to its word, a shape
    that the engine never sends. *)

val star_append_laws : string list
(** The role of the law of the concatenations of words of the stars of
    classes, [star_characters_append], that the replay of an append in such
    a star reads. *)

val star_append_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay the appends in the stars of classes, if
    it cannot: it binds no memberships, or not the law of
    {!star_append_laws}. *)

val star_append_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> string option
(** [star_append_refusal ~node m] is why the clause of the membership node
    [m] of a concatenation in the star of a class is not replayed, read from
    the nodes alone: [m] is no membership in the star of a class of letters,
    or its word is no concatenation, a shape that the engine never sends. *)

val star_factor_laws : string list
(** The role of the law of the concatenations of words of the stars of
    classes, [star_characters_append], whose forward half the replay of a
    factor of a word of such a star reads. *)

val star_factor_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay the factors of words of the stars of
    classes, if it cannot: it binds no memberships, or not the law of
    {!star_factor_laws}. *)

val star_factor_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> Graded_rational.natural -> string option
(** [star_factor_refusal ~node m y] is why the clause of a part of the
    concatenation [y] equal to the word of the membership node [m] is not
    replayed, read from the nodes alone: [m] is no membership in the star of
    a class of letters, or [y] is no concatenation, a shape that the engine
    never sends. *)

val derivation_laws : string list
(** The role of the law of the derivatives of expressions by the codes of
    literals, [literal_derivative_language], that the replay of a
    derivation reads. *)

val derivation_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay the derivations of memberships, if it
    cannot: it binds no memberships, or not the law of
    {!derivation_laws}. *)

val derivation_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> string option
(** [derivation_refusal ~node m] is why the clause of a derivation of the
    membership node [m] is not replayed, read from the nodes alone: [m] is
    no membership in the language of an expression, or its word is no
    concatenation whose first part is a literal of a nonempty word, a shape
    that the engine never sends. *)

val covered :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  asserted:Graded_rational.natural list -> Graded_rational.natural -> bool
(** [covered ~node ~asserted x] is whether the word of the node [x] lies
    over the alphabet by the asserted Boolean nodes [asserted], read from the
    nodes alone: it is the word of an asserted membership, a slice of a
    covered word (a substring, prefix, suffix or character of it), or a
    concatenation of covered words. *)

val common_word_laws : string list
(** The roles of the laws that the replay of a combination of memberships
    with no common word reads, beyond one true membership in the language
    of no word or of a class: [regex_language_word_over], [everything_member],
    [intersection_language] and [witness_no_word_language]. *)

val common_word_denial_laws : string list
(** The role of the law of the normal negation of a denied membership,
    [negation_outside_language], which such a replay also reads when the
    combination denies a membership. *)

val no_common_word_missing : Reflective_strings.t ->
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  (Graded_rational.natural * bool) list -> string option
(** [no_common_word_missing strings ~node ms] is why an interface cannot
    replay the combination [ms] of memberships of given truths with no
    common word, if it cannot: {!missing} for one true membership in the
    language of no word or of a class, and otherwise not every law of
    {!common_word_laws}, of {!common_word_denial_laws} when a membership is
    denied, and of {!alphabet_laws} when every membership is. *)

val no_common_word_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  ?asserted:Graded_rational.natural list -> Graded_rational.natural -> (Graded_rational.natural * bool) list ->
  exclusion option
(** [no_common_word_refusal ~node ?asserted x ms] is why the clause of
    [NoCommonWord x ms] is not replayed, read from the nodes alone: a
    {!Shape} when a node of [ms] is no membership in the language of an
    expression, and an {!Alphabet} when every membership is denied and the
    word of [x] is not {!covered} by the asserted nodes, so that it may
    hold a character beyond the alphabet. *)

val refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  ?asserted:Graded_rational.natural list -> truth:bool -> Graded_rational.natural -> Graded_rational.natural ->
  exclusion option
(** [refusal ~node ?asserted ~truth m k] is why the [k]-th clause of the
    unfolding of the membership node [m], or of its denial when not
    [truth], is not replayed, read from the nodes alone: a {!Shape} when
    [m] is no membership in the language of an expression, and an
    {!Alphabet} for the first clause of a denied membership in a class or
    an expression other than the empty word, at a word that is not
    {!covered} by the asserted nodes [asserted], none by default. At the
    SMT level that clause rests on every letter lying in SMT-LIB's
    alphabet; a source word may hold a character beyond U+2FFFF, which no
    class holds, and the clause's literals do not exclude one. A covered
    word holds none, since an asserted membership puts its letters in the
    alphabet. *)

val create :
  control:Search_control.t -> computation:Computation.environment -> context:term list -> bound:World.t ->
  Reflective_strings.t -> t
(** The replay through an interface that binds the coding and membership
    roles, under a goal's context and bound. Refused for an interface
    without those roles. *)

val lacking : Reflective_strings.t -> string list -> string option
(** [lacking strings roles] is why an interface cannot replay by the laws
    of [roles], if it cannot: it binds no memberships, or not every one of
    those laws. *)

val interface : t -> Reflective_strings.t
(** The interface that a replay reads. *)

val at : t -> string -> (string * term) list -> thm
(** [at t role bindings] is the law that the interface binds to [role], at
    the terms [bindings] gives for its universally bound variables, which
    are named as the library states it. Refused for a law the interface
    does not bind, or a variable that [bindings] does not name. *)

val close : ?target:term -> t -> string -> Clause.literal list -> thm list -> thm
(** [close ?target t what clause facts] proves falsity from the hypotheses
    of [clause] and [facts] by intuitionistic search, each of them, and the
    statement sought, first computed as replay computes a statement; given
    a [target], the atom of a positive literal, it proves the target from
    the hypotheses of the other literals instead where search does. Refused
    with [what] when search proves neither. *)

val star_slice :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_rational.natural -> Graded_rational.natural -> Clause.literal list -> thm
(** [star_slice t ~term ~node m s clause] proves falsity from the hypotheses
    of [clause], [[¬m; s ∈ C*]], for the membership node [m] of a word [x]
    in the star [C*] of a class of letters and its slice [s], unless
    {!star_slice_refusal} names it. [term] and [node] read the extended
    table, which denotes [s] as a prefix of a suffix of [x], or a prefix or
    a suffix of it. From [m], each [take n w] and [drop n w] of a word [w]
    of [C*] lies in [C*] ([star_characters_take], [star_characters_drop]). *)

val star_append :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_rational.natural -> Clause.literal list -> thm
(** [star_append t ~term ~node m clause] proves falsity from the hypotheses
    of [clause], [[m; x_1 ∉ C*; …; x_n ∉ C*]], for the membership node
    [m] of a concatenation [x] of [x_1, …, x_n] in the star [C*] of a class
    of letters, unless {!star_append_refusal} names it. [term] denotes [x]
    as nested appends, and each [u ++ v] of words of [C*] lies in [C*]
    ([star_characters_append]). *)

val star_factor :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_rational.natural -> Graded_rational.natural -> Graded_rational.natural ->
  Clause.literal list -> thm
(** [star_factor t ~term ~node m y k clause] proves falsity from the
    hypotheses of [clause], [[¬m; ¬(x = y); y_k ∈ C*]], or [[¬m; y_k ∈ C*]]
    when [y] is [x], for the membership node [m] of [x] in the star [C*] of
    a class of letters and the part [y_k] of the concatenation [y], unless
    {!star_factor_refusal} names it. [term] denotes [y] as nested appends,
    and each part of a word [u ++ v] of [C*] lies in [C*], by the forward
    half of [star_characters_append]. *)

val derive :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_rational.natural -> Clause.literal list -> thm
(** [derive t ~term ~node m clause] proves falsity from the hypotheses of
    [clause], [[¬m; y ∈ ∂_w R]] of [Derive m] or [[m; ¬(y ∈ ∂_w R)]] of
    [DeriveNegated m], for the membership node [m] of a concatenation in
    [R] whose first part is the literal [w] and whose rest is [y], unless
    {!derivation_refusal} names it. The literal's codes [u] are read from
    its letters, and [y ∈ ∂_u R] holds exactly when [map char_of u ++ y ∈ R]
    ([literal_derivative_language]), with its premises on [u] computed. *)

val no_common_word :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  ?memberships:thm list -> Graded_rational.natural -> (Graded_rational.natural * bool) list ->
  Graded_rational.natural -> Clause.literal list -> thm
(** [no_common_word t ~term ~node ?memberships x ms fuel clause] proves
    falsity from the hypotheses of [clause], the clause of
    [NoCommonWord x ms fuel], which denies each membership [y_i ∈ R_i] of
    [ms] at its truth and, for each [y_i] other than [x], [y_i = x], unless
    {!no_common_word_refusal} names it. One true membership in the language
    of no word is denied by [empty_language], and one in a class by its
    letters in the alphabet, which compute to none
    ([characters_letters_language], [no_characters_language]). Otherwise
    each [y_i = x] carries its membership to [x]; [x] is over the alphabet,
    as the word of a true membership ([regex_language_word_over]) or as the
    asserted [memberships] put it, so it lies in the expression
    [Complement Empty] of every such word ([everything_member]), and then in
    the common language that the engine searched: that expression met, by
    normal intersections in the order of [ms], with each [R_i] of a true
    membership and with the normal negation of each [R_i] of a denied one
    ([intersection_language], [negation_outside_language]). The search with
    the fuel [fuel] finds no word of the common language, which the premises
    of [witness_no_word_language], computed, establish, so [x] lies in no
    language. *)

val unfold :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  ?memberships:thm list -> truth:bool -> Graded_rational.natural -> Graded_rational.natural ->
  Clause.literal list -> thm
(** [unfold t ~term ~node ?memberships ~truth m k clause] proves falsity from the
    hypotheses of [clause], the [k]-th clause of the unfolding of the
    membership node [m] of a word [x] in the language of [R], when [truth],
    and of its denial otherwise, unless {!refusal} names it. [term] and
    [node] read the extended table. By [R]:
    - no word, [[¬m]], by [empty_language];
    - the empty word, [[¬m; x = ε]] or [[m; ¬(x = ε)]], by
      [epsilon_language];
    - a class [c] of a true membership, by the letters of [c] in the
      alphabet: [[¬m]] for none, [[¬m; x = [a]]] for one, and the halves of
      one interval or its first interval and the rest;
    - any other expression, the cover of a true membership by the classes
      of its derivatives, [[¬m; x = ε; h ∈ C₁; …]], a step
      [[¬m; x = ε; ¬(h ∈ C); t ∈ D]] or its denial's, and the clause of the
      empty word when [R]'s nullability disagrees with the membership;
    - the first clause of a denied membership, at a word [x] that the
      theorems [memberships] of asserted memberships put over the alphabet,
      [⊢ word_over (alphabet k) x]: of the word of one by
      [regex_language_word_over], of a side of a cut of such a word by
      [take_drop] and [word_over_append], and of a concatenation of such
      words by [word_over_append]. The outside clause of a class [c],
      [[m; ¬(ℓ(x) = 1); x ∈ Σ ∖ c]], is then [outside_language], the cover
      [[m; x = ε; h ∈ C₁; …]] is [derivatives_cover_word], and the clause
      [[m]] of an expression that accepts every word is
      [accepts_every_word_language]. The theorem rests on the hypotheses of
      the membership theorems it uses.
    A membership law the interface does not bind, a word that no asserted
    membership puts over the alphabet, or a clause of another shape, is
    refused. *)

val loop :
  t -> term:(int -> term) -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  constructors:(simple_type -> term list option) -> Graded_solvers.Smt_engine.side ->
  Graded_rational.natural -> Graded_rational.natural -> Graded_rational.natural -> Graded_rational.natural ->
  Clause.literal list -> thm
(** [loop t ~term ~node ~constructors side s u i j clause] proves falsity
    from the hypotheses of [clause], the clause [[¬(s = u); A_i; x ∈ L]] of
    the loop of the component [x] at [i] of [s], read from the side, that is
    also the component at [j > i] of [u]: [s = u] and the denials of the
    equations of the first [i] components, with the denial of the
    membership of [x] in the language [L] of the loop of the word [w] that
    the literals between spell. The concatenations of what the side reads
    of the components then agree after the first [i]
    ([concat_drop_agree], from the back of the reversals in reverse order
    by [reverse_concat]), so that, through the codes of the letters, the
    word of [x] read from the side meets itself again after [w], and so lies
    in [L] ([loop_member], [unicode_language]). [constructors] gives the two
    sides of [loop_member]. A clause of another shape is refused. *)

val length_laws : string list
(** The roles of the laws that the replay of lengths reads. *)

val length_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay lengths, if it cannot: it binds no
    memberships, or not every law of {!length_laws}. *)

val length_facts :
  t -> arithmetic:Algebra_laws.environment -> term:(int -> term) ->
  node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_solvers.Smt_engine.Logic.SMT.Strings.Theory.Certificate.string_lemma -> Clause.literal list -> thm list
(** [length_facts t ~arithmetic ~term ~node lemma clause] gives the facts
    from which the laws of the length's carrier refute the hypotheses of
    [clause], for a lemma whose clause is arithmetic: [0 ≤ ℓ(x)] by the
    carrier's law for [LengthNonnegative x]
    ({!Linear_arithmetic.nonnegative}), and, for [LengthConcatenation u] of
    the concatenation [x₀ · (x₁ · ⋯ · xₙ₋₁)], [ℓ(xₖ · r) = ℓ(xₖ) + ℓ(r)] by
    [length_append] at each component but the last, or the computation of
    the clause's closed literal when [u] has no component. Refused for any
    other lemma.
    For [Cycle s i j], whose clause [[¬(s = xᵢ); xⱼ = ε]] names two
    components of [s], the facts are [length_append] along [s], the
    lengths of [s] and [xᵢ] equal by the clause's [s = xᵢ], the components'
    lengths nonnegative, and [¬(ℓ(xⱼ) = 0)] from [¬(xⱼ = ε)] by
    [length_zero]. *)

val length : ?target:term -> t -> term:(int -> term) ->
  Graded_solvers.Smt_engine.Logic.SMT.Strings.Theory.Certificate.string_lemma -> Clause.literal list -> thm
(** [length ?target t ~term lemma clause] proves falsity from the
    hypotheses of [clause] for a lemma whose clause its laws close:
    [[ℓ(w) = n]] for [LengthLiteral] of a literal [w] of [n] letters, by
    computation, and [[¬(ℓ(x) = 0); x = ε]] for [EmptyLength x], by
    [length_zero]. Given a [target], the atom of a positive literal of
    [clause], it proves the target from the hypotheses of the other
    literals instead where the laws do, as they prove [x = ε] from
    [ℓ(x) = 0]. Refused for any other lemma or a clause of another shape. *)

val comparison_laws : string list
(** The roles of the laws that the replay of comparisons reads. *)

val comparison_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay comparisons, if it cannot: it binds no
    memberships, not every law of {!comparison_laws}, or its words, letters
    and length other than as constants. *)

val compare : ?target:term -> t -> term:(int -> term) ->
  node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_solvers.Smt_engine.Logic.SMT.Strings.Theory.Certificate.string_lemma -> Clause.literal list -> thm
(** [compare ?target t ~term ~node lemma clause] proves falsity from the
    hypotheses of the clause of a comparison of the components [xᵢ] and
    [yᵢ] of two nodes [s] and [u] read from a side, or the clause's
    positive atom when it is the [target]. The lists of the words that the
    side reads of them, the words themselves from the front and their
    reversals in reverse order from the back, have one concatenation by the
    clause's [s = u], and agree on their first components by its equations
    of them, each read from the side:
    - [Associate t u], [[t = u]] for two nodes of one expansion, by
      computation and [append_assoc] with [append_nil], which need no side;
    - [Unify σ s u i], [[¬(s = u); A_i; ¬(ℓ(x) = ℓ(y)); x = y]], by
      [agreeing_factors_equal] at the components [x] and [y] at [i], whose
      lengths agree from the back by [length_reverse];
    - [EndpointEmpty σ s u j], [[¬(s = u); A_n; y = ε]] for the [n]
      components of [s] and the component [y] at [j ≥ n] of [u], by
      [factors_beyond];
    - [EndpointConflict σ s u j], [[¬(s = u); A_n]], by [factors_beyond]
      at a nonempty literal [y], whose length computes.
    - [LetterConflict σ s u i], [[¬(s = u); A_i]] for two nonempty
      literals at [i] whose first letters from the front, or last from the
      back, differ: those letters agree by [agreeing_factors_letters], so
      their codes do, which compute to different numbers;
    - [AtomSplit Front s u i], by [agreeing_factors_extend], one component
      at [i] being the other followed by the rest of itself;
    - [LetterSplit Front s u i] for a one-letter literal [y] at [i], by
      [agreeing_factors_letter], the other component being empty or
      beginning with [y]'s letter.
    From the back an equation of reversals gives one of words by
    [reverse_reverse]. Refused for any other lemma or a clause of another
    shape. *)

val split_laws : string list
(** The roles of the laws, beyond {!comparison_laws}, that the replay of
    letter conflicts and splits reads. *)

val split_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay letter conflicts and splits, if it
    cannot: {!comparison_missing}, or it binds not every law of
    {!split_laws}. *)

val split_refusal :
  Graded_solvers.Smt_engine.Logic.SMT.Strings.Theory.Certificate.string_lemma -> string option
(** Why a split is not replayed, read from the lemma alone: an atom or
    letter split from the back. The engine compares forms from the back
    only for inferences that need no split, so it does not send them. *)

val evaluation_laws : string list
(** The roles of the laws that the replay of evaluations reads. *)

val evaluation_missing : Reflective_strings.t -> string option
(** Why an interface cannot replay evaluations, if it cannot: it binds no
    memberships, or not every law of {!evaluation_laws}. *)

val evaluation_refusal :
  node:(Graded_rational.natural -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node option) ->
  Graded_rational.natural -> string option
(** [evaluation_refusal ~node u] is why the evaluation of the node [u] is
    not replayed, read from the nodes alone: [u] applies an operation other
    than those that quotation reads and evaluation gives a value, the
    length, a slice and a membership. Quotation reads no other, so the
    engine never sends such an evaluation. *)

val evaluate : ?target:term -> t -> Clause.literal list -> thm
(** [evaluate ?target t clause] proves falsity from the hypotheses of the
    clause of an evaluation, unless {!evaluation_refusal} names it, or the
    clause's atom when it is the [target]: [[u = v]] for an application [u]
    of a length or a slice to literals and numerals, when [u] and its
    value [v] compute to one term, and [[m]] or [[¬m]] for the membership
    [m] of a literal word in the language of an expression, by
    [accepts_language], whose matcher computes. Refused for a clause of
    another shape, or a value that the source operation does not compute. *)
