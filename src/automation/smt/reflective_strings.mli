(** The checked descriptor of a registered finite-word interface, by which
    the engine route of [smt] quotes words ({!Smt_terms}) and replays string
    lemmas ({!String_replay}).

    The interface is supplied explicitly by the current theory. No library
    names, printed types or native Boolean answers create proof authority. *)

type t

val create : ?control:Search_control.t -> Kernel.signature ->
  Reflection_registry.entry -> t
(** Validate the named source vocabulary and the receiving declaration
    identities. Raises {!Refusal.Refused} on an invalid ABI. The closed checker and
    soundness are independently checked by the registry; the route reads
    neither. A descriptor belongs to its immutable entry, not a request.

    The required term roles are [source_append], [source_length] and
    [empty_word], at the carrier's append, length and empty word.
    Optional reversal evidence is supplied as one complete capability: term
    [source_reverse] and facts [reverse_append], [reverse_reverse]. The laws
    must be closed instances of [reverse (a ++ b) = reverse b ++ reverse a]
    and [reverse (reverse a) = a] for the actual registered operations.
    Quantifier names/order and theorem type variables are independent of the
    registration; checked instantiation canonicalizes them. A partial bundle,
    foreign operation or another law scheme is refused.
    Optional symbolic append lengths require the complete pair [natural_add]
    (a closed [nat -> nat -> nat] operation, including its actual dictionary)
    and fact [length_append], exactly [forall a b. length (append a b) =
    natural_add (length a) (length b)] for the actual registered operations.
    Independent theorem variables/order are canonicalized; a partial pair or
    another dictionary/law scheme is refused. Only admitted actual source
    evidence is used.
    Optional slicing requires [source_take], [source_drop] and the closed
    facts [take_drop], [take_append_length], [drop_append_length] together.
    The exact schemes are [take n a ++ drop n a = a],
    [take (length a) (a ++ b) = a] and [drop (length a) (a ++ b) = b].
    Operations are checked nominally and theorem parameters independently.
    Slicing can additionally bind [take_length] and [drop_length] together,
    exactly [take (length a) a = a] and [drop (length a) a = empty_word].
    This pair requires the slicing capability and uses each law's actual
    grade independently of the append-boundary laws.
    Optional slice lengths require [natural_le], [natural_subtract] and the
    exact closed facts [length_take], [length_take_le], [length_drop]. These
    state respectively [n <= length a ==> length (take n a) = n],
    [length (take n a) <= n], and [length (drop n a) = length a - n].
    The comparison and truncated subtraction are the actual bound source
    operations, including their dictionaries; another scheme is refused.
    Optional term role [coding] is the closed coding of the carrier's
    letters, such as [Coding code character_codes] at [list char]. Its type
    must apply one type constructor to exactly the carrier's letter type,
    and differ from the carrier. It carries no law: a quotation reads a
    membership only at a coding alpha-equal to it, and the prover never uses
    it.
    Optional term roles [word_cons] and [character], together, write literal
    words: [word_cons] adds a letter in front of a word, and [character]
    names the letter of a natural code, such as [Cons] and [char_of] at
    [list char]. Optional term roles [regex_language] and [word_member],
    together and only with [coding], read memberships: [regex_language]
    takes the coding and an expression of a closed type to a set of words,
    and [word_member] is membership in such a set. These carry no law
    either; quotation reads by them, and replay states its own laws.
    Optional term role [first_difference] is the closed first difference of
    two words, of type [carrier -> carrier -> nat], such as
    [first_difference] at [list char] with its dictionary applied. It
    carries no law either: quotation does not read it, and the replay of
    the engine's first differences, which denotation gives by it, states
    its own laws.
    Typed vocabulary alone does not establish its semantics: each proposed
    clause and its transport to the actual goal are independently checked. *)

val coding : t -> Kernel.term option
(** The bound [coding] role, or [None] when the interface binds none. *)

val carrier : t -> Kernel.simple_type
(** The type of the source words. *)

val source_append : t -> Kernel.term
val source_length : t -> Kernel.term
val empty_word : t -> Kernel.term
(** The bound [source_append], [source_length] and [empty_word] roles. *)

val slices : t -> (Kernel.term * Kernel.term) option
(** The [source_take] and [source_drop] roles of the slicing capability. *)

val first_difference : t -> Kernel.term option
(** The [first_difference] role, when the interface binds it. *)

val letters : t -> (Kernel.term * Kernel.term) option
(** The [word_cons] and [character] roles, when the interface binds them. *)

val membership : t -> (Kernel.term * Kernel.term) option
(** The [regex_language] and [word_member] roles, when the interface binds
    them. *)

val law : t -> string -> Kernel.thm option
(** The fact the interface binds to a role, such as a membership law that
    string replay instantiates, or [None]. *)

val reversal_instances : t -> Kernel.term list -> Kernel.thm list
(** The instances of the reversal capability's laws at each reversal
    [reverse t] of the statements, outside binders, whose word [t] is not
    itself a reversal: [reverse (reverse t) = t] ([reverse_reverse]),
    [length (reverse t) = length t] when the interface binds the fact
    [length_reverse], and [reverse (a ++ b) = reverse b ++ reverse a]
    ([reverse_append]) for [t = a ++ b], whose reversals of [a] and [b] are
    visited in turn. Each word is visited once, and every word visited is
    a part of a statement's, so the instances are finitely many. None
    without the capability. *)
