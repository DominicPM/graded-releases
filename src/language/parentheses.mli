(** Grouping parentheses that a fragment of mathematics reads the same
    without: those whose removal leaves the fragment the same syntax, so
    that elaboration reads it as it did, and leaves a reading that a
    mathematician gets right without knowing the precedence table of the
    notation in scope.

    A reader knows the relative precedence of the notation one theory or
    bundle declares, its family, at different precedences, as its author
    arranged it, as [a + b ⋅ c] and [n mod b ^ k] are read; that an
    operator repeated at one precedence groups as it associates, as
    [a + b + c]; that application binds more tightly than any infix
    operator, as [f x + 1]; and that a relation, notation at
    {!Mixfix.relation_precedence}, binds more loosely than any operation
    and more tightly than any connective, as [x ∈ A ∧ y ∈ B] and
    [a + b ≤ c] are read, whatever their families. A binder, a λ or a
    notation reaching as far right as it can, is known to reach to the end
    of what holds it after a connective, as in [p ∧ ∀x. P x].

    Parentheses that tell a reader anything else are needed, though the
    grammar reads the fragment the same without them:
    - those around a relation that is an operand of another relation, as
      in [x = (y = z)] or [(a == b) = (c == d)];
    - those around an infix expression, one written from an operand on its
      left to another after it, that is a prefix operator's operand, as in
      [¬(p - 1 ∣ k)], [-(a ^ b)] or [¬(S ⊨ {P} c {Q})], and around an
      application that is a prefix operator's operand, which reads
      otherwise as the operator applied to the function alone, or as one
      more argument after an operator spelled as a word, as in
      [↑(Suc n)], [-(f x)] or [notb (inside v)];
    - those that close a binder's body before text that follows it, as in
      [(↑(Σa < p. f a) : ℚ)] or [[m ..< m + (Σn ← ns. n)]], unless it is
      a group's closing parenthesis or the literal closing a notation whose
      slot the group fills alone, as in [{x | (∀y. P y)}]; and those
      around a binder that is the right operand of a relation or an
      operation, whatever its body, as in [d ∣ (Σa < p. f a - g a)] or
      [(Σi ∈ s. f i) = (Σi ∈ s. g i)];
    - those around an application before a bracket its notation opens,
      which a reader takes for the neighbour of the last argument alone,
      as in [(map_coefficients g Q)(b) = 0], and those around such a
      notation, an update, subscript or substitution, written as an
      application's argument, which a reader takes to apply to the whole
      application without them, as in [map ((g x)(i := a)) xs];
    - those that separate an infix expression from a different infix
      operator of the same rank, connective, relation or operation, around
      it, of another family, as in [(m + k) # xs], or of its family at the
      same precedence, which only the precedence table groups, on either
      side, as in [(x mod p) ⋅ y], [(a ⋅ b) mod p] or [x # (ys ++ zs)]; the
      same operator repeated is grouped as it associates, as in
      [(a + b) + c] or [xs ++ (ys ++ zs)].
    Type syntax, whose few operators have their conventional precedence, is
    decided by reading alone. *)

type redundant = {
  opening : Source.range;  (** The opening parenthesis. *)
  closing : Source.range;  (** The closing parenthesis. *)
  removal : Diagnostic.edit list;
      (** The edits that remove the pair: each parenthesis deleted, or
          replaced by a blank where the text on either side of it would
          otherwise run together into one token. *)
}

type reader =
  | Packed  (** Read as a term with choices, {!Math_syntax.parse_term}. *)
  | Trees of Math_syntax.category  (** Read as trees of a category, {!Math_syntax.parse}. *)

val find :
  ?cancelled:(unit -> bool) -> ?equated:bool -> notation:Notation.t -> reader:reader ->
  delimited:(removed:Source.range list -> bool) -> readings:Math_syntax.tree list ->
  groups:(Source.range * Source.range) list -> budget:int -> Source.range -> redundant list * int
(** [find ~equated ~notation ~reader ~delimited ~readings ~groups ~budget input]:
    of the [groups], the opening and closing parentheses of the groups a
    reading of [input] decoded ({!Math_syntax.parse}'s [grouped]), those
    whose removal leaves the input reading, by [reader] under [notation],
    as [readings], the readings it was read as, the same syntax
    ({!Math_syntax.same_reading}), and that [delimited] says leave the
    input where it was: as the outer syntax finds where it ends, given the
    parentheses removed, since a parenthesis may hide a token that would
    end it, as in a guard [when (x = 0) = …]. The text without them is read
    whole, so precedence, associativity, the reach of binders and the
    sections a parenthesis makes are all as the reader has them; a pair
    within another group is decided by reading that group's text alone, as
    the grammar reads it whatever surrounds it. A pair the readings
    certainly need is not read again: an application, abstraction or
    notation looser than an atom, or a notation opening a bracket after its
    left operand, written as an application's argument, an
    applied type as a type constructor's argument, an operand at either
    edge of a notation looser than its slot there, or a binder on its left,
    and the pairs a reader needs, as above, unless the pair holds only
    another pair, which a reader then needs in its place. With [equated],
    the input is the right side of an equation its command writes, as a
    definition's [f x = t] is, so that a pair around the whole of it
    holding a relation is needed, as in [f x = (y = z)]; by default it is
    not. The pairs are considered outermost first, each redundant on its
    own, and all of them must be removable together; where they are not, a
    pair is kept only if it is removable together with those kept before
    it, so that each can be removed alone and all of them together. Returns the redundant pairs, in
    that order, and the number of readings spent, at most [budget]; a pair
    left when the budget is spent is not reported. *)
