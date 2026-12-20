(** The machine words of one type, as the engine route reads them through
    the bit-vector theory's reflection interface on words
    ([Logic.SMT.BitVector.Theory.Reflection], handler [bitvector_theory]).

    A descriptor belongs to a word type that the interface's carrier
    [word α] matches, with the dimension dictionary the goal's instances
    give it and its width, which the goal's computation gives as a numeral.
    The interface binds the embedding [embed] of words into bitvectors, the
    width [source_width] and the literal [source_literal] of a dictionary,
    and, as facts, the laws of the reference semantics on the bitvectors of
    words, [apply f [embed x; …] = Just (embed (g x …))] for an operator [f]
    that a word operation [g] expresses, and the literal laws. Quotation
    reads a word term by the law whose right side it matches, so the laws,
    not declaration names, decide what is read:
    - [embed_not], [embed_and], [embed_or], [embed_xor], [embed_negate],
      [embed_add], [embed_subtract], [embed_multiply], [embed_remainder],
      [embed_signed_remainder], [embed_divide_or_ones],
      [embed_signed_quotient] and [embed_signed_modulo]: the operator over
      the operand words, the quotients and the signed modulo by operations
      that are total as SMT-LIB's are;
    - [embed_shift_left] and [embed_shift_right]: a shift by the unsigned
      value of a word of the same type, over the two words;
    - [embed_shift_left_literal] and [embed_shift_right_literal]: a shift by
      a numeral below two to the width, over the word and the literal of
      that value;
    - [embed_shift_left_resized] and [embed_shift_right_resized]: a shift by
      the unsigned value of a word of a type no wider, over the word and
      the amount resized to the type;
    - [embed_shift_left_widened] and [embed_shift_right_widened]: a shift by
      the unsigned value of a word of a wider type, the extraction of the
      low digits, as many as the width has, of the shift at that type of
      the word resized to it;
    - [embed_zero_extend]: a word of a type no wider resized to the type,
      the zero extension by the difference of the widths of that word,
      which quotation reads at its own type;
    - [embed_extract_low]: a word of a wider type resized to the type, the
      extraction of its low digits, as many as the width has;
    - [embed_arithmetic_shift_right], [embed_arithmetic_shift_right_literal],
      [embed_arithmetic_shift_right_resized] and
      [embed_arithmetic_shift_right_widened]: the arithmetic shift right,
      its amount read as for the logical shifts, the word extended by its
      sign where the shift is at a wider type;
    - [embed_sign_extend]: a word of a type no wider resized by its sign to
      the type, the sign extension by the difference of the widths;
    - [embed_extract]: a subrange [x[high : low]] of a word of any type at a
      type of the width [high + 1 - low], the extraction at those positions;
    - [embed_repeat]: the digits of a word of a type whose width divides the
      type's repeated to the type, the repetition by the quotient of the
      widths;
    - [embed_rotate_left] and [embed_rotate_right]: the rotation of a word
      of the type by a numeral amount;
    - [embed_concatenate_resized]: the concatenation of two words of any
      types resized to a type of the sum of their widths, the concatenation
      of the two words, which quotation reads at their own types. The
      engine's sort of words is their width, and it shares a node between
      types of one width, so each width belongs to one type in a goal
      ({!Smt_terms.machine_words}); the concatenation's own type of the sum
      is never quoted;
    - zero, one and a numeral of the type ([literal_zero], [literal_one],
      [literal_numeral]) and [source_literal n] for a numeral [n], each
      below two to the width: the constant of the width with that value.
    A proposition is read by the comparison laws [compare_less],
    [compare_less_equal], [compare_signed_less] and
    [compare_signed_less_equal], [(t (embed x) (embed y)) = True ⇔ p x y]
    for the test [t] of the reference semantics' comparison, as the
    comparison of [x] and [y] that its right side [p x y] makes.
    The quotients, whose laws assume a nonzero divisor where words and
    SMT-LIB disagree, and every other term of the type, are opaque to
    quotation. Nothing read here carries proof authority: replay
    instantiates the same laws. *)

open Kernel

type t
(** The words of one type: its embedding, width and laws. *)

val create :
  control:Search_control.t -> computation:Computation.environment -> context:term list -> bound:World.t ->
  instantiation:(simple_type * type_variable) list -> Reflection_registry.entry -> t option
(** The words of the instance of the interface's carrier that
    [instantiation] gives, as {!Reflection_registry.select} finds it;
    [None] when its dimension dictionary does not resolve under [context] or
    its width does not compute to a positive numeral, so that its words are
    opaque. Refused with {!Refusal.Refused} for an interface of another handler, or
    without the roles [embed], [source_width] and [source_literal], the
    natural evidence ({!Natural_evidence}) or the law [embed_size]. *)

val carrier : t -> simple_type
(** The word type. *)

val width : t -> int
(** The number of bits of a word. *)

val embed : t -> term
(** The embedding of the type's words into bitvectors, at its dictionary. *)

val read :
  control:Search_control.t -> t -> term ->
  (Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator.operator * term list) option
(** [read ~control words term] is the operator and the operand words of a
    word [term] that a law of the interface reads, as above; a literal has
    no operands. [None] for a term of another type or one no law reads. *)

val read_comparison :
  control:Search_control.t -> t -> term ->
  (Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator.operator * term list) option
(** [read_comparison ~control words p] is the comparison operator and the
    two compared words of a proposition [p] that a comparison law reads, as
    above; [None] for another proposition. *)

val comparison_law :
  t -> Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator.operator -> term -> term -> thm option
(** [comparison_law words f x y] is the comparison law of the operator [f]
    at the words [x] and [y],
    [⊢ (t (embed x) (embed y)) = True ⇔ p x y], by which replay reads the
    wire linked to a comparison as its proposition; [None] for an operator
    that no comparison law reads. *)

val denote :
  t -> Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator.operator -> term list -> term option
(** [denote words operator operands] is the word that the operator applied
    to the operand words denotes by the law that reads it, the constant of
    a value [n] being [source_literal n], an operator whose law reads words
    of the type or of other types, such as an extension, an extraction, a
    repetition, a rotation or a concatenation, the source of that law at
    the operands' types and at the parameters that its instance gives, and
    a comparison of two words the proposition of its law; [None] for an
    operator that no law reads. *)

val laws : t -> thm list
(** The laws of the operators that {!read} reads, at the type's dictionary,
    universally quantified over their operand words, with the width written
    as its numeral: the equations by which replay evaluates a telescope of
    the type's words. The quotients' and the literal shifts' laws, whose
    premises need the operands, and the laws of words of a type no wider
    or of another type ({!cross_law}) are not among them. *)

val cross_law : control:Search_control.t -> t -> term -> (thm * term list) list
(** [cross_law ~control words source] is the laws that read the word
    [source] from words of a type no wider or of other types, or at
    parameters that its instance gives: a resized shift amount, an
    extension, an extraction, a repetition, a rotation, a concatenation or
    a shift at a wider type, at the types and dictionaries they read it at:
    each universally quantified over its operand words, its premise relating
    the widths discharged by computation and the parameters of its operator
    written as their numerals, as a telescope's entry writes its operator;
    each with the operations of its source and of the words within it, such
    as a resized concatenation's, at those dictionaries, cutpoints of
    computation as {!opaque} gives the others. A resize to a type of the
    same width has both the zero extension and the extraction of the low
    digits, which a rewrite may write. Empty for a source that no such law
    reads. *)

val opaque : t -> term list
(** The operations of the type's words that replay computes only by the
    interface's laws, as cutpoints of computation: the embedding, the
    literal [source_literal], and the operation of the source word of each
    law that {!read} reads, at its leading arguments such as its
    dictionary. A value computed with them opaque writes each word as the
    laws write it, as quotation reads the source. The operations of the
    laws of words of a type no wider or of another type are given at their
    types by {!cross_law}. *)

val size_law : t -> thm
(** [⊢ ∀x. size (embed x) = w], [w] the numeral of the width. *)

val shift_law :
  t -> Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator.operator -> int -> thm option
(** [shift_law words operator k], for a shift operator and an amount [k]
    below two to the width, is the law of the shift by the literal [k] with
    its premise discharged and the amount written as the embedding of its
    literal, as a telescope's constant entry evaluates:
    [⊢ ∀x. apply f [embed x; embed (source_literal k)] = Just (embed (g x k))],
    the amount's bitvector rewritten by the interface's law
    [embed_literal_bits] of the bits of a literal; [None] for an operator
    that no literal shift law reads. *)

val interface : t -> Reflection_registry.entry
(** The interface that the descriptor reads. *)

val computation : t -> Computation.environment
(** The goal's computation with the interface's closed natural evidence
    ({!Natural_evidence}), by which replay evaluates telescopes. *)

val normal : control:Search_control.t -> t list -> Conversion.conversion
(** [⊢ t = t'], [t'] the term [t] with every literal of the types of the
    descriptors, as {!read} reads one, written as [source_literal n] for the
    numeral [n] of its value, by the interface's literal laws, and every
    other closed natural, such as the amount of a shift, as its numeral, by
    computation from its literals so written. *)
