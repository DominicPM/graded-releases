(** Human-readable mathematical display and explicitly selected source output.

    The unqualified APIs are for people: they use registered notation,
    qualified names, readable type annotations and the public [@name] form
    when a constant's dictionary arguments must remain explicit. They never
    fall back to the parser's internal term or type serialisation. Where an
    unambiguous display is unavailable, a term is a clearly labelled, bounded
    preview; an otherwise unspellable variable or type is identified by a
    descriptive fragment.

    A function whose body is an infix operator's expression with the bound
    variable as exactly one operand at the open end of the outermost
    operator, or of a chain of operators of its precedence that associate
    that way, is written as the section [(· ⊕ b)] or [(a ⊕ ·)] that reads
    back as it ({!Math_syntax.placeholder}); any other function, and any
    display in ASCII or with annotated binders, keeps its [λ].

    Source generation and parser round-trip checks must explicitly select
    {!Round_trip}. Its escape grammar is a machine representation, not a
    diagnostic, hover, theorem card or documentation fallback. *)

open Kernel

type options = {
  context : Syntax_context.t;
  print_types : bool;
      (** Show readable type annotations. In {!Round_trip}, select the exact
          typed serialisation instead. *)
  expand_aliases : bool;
      (** Show underlying types without contracting named type aliases. *)
  unicode : bool;
  fixed : term list;
      (** Variables fixed by the surrounding proof or statement. *)
  margin : int;
      (** Preferred line width; responsive clients may choose a large margin. *)
}

val options : Syntax_context.t -> options
(** Unicode, readable output, no fixed variables and the standard margin. *)

val pp_type : options -> Format.formatter -> simple_type -> unit
(** Display a type with its registered notation and conventional precedence. *)

val pp_var : options -> Format.formatter -> term -> unit
(** Display a variable, distinguishing an ambiguous name with its role and
    type. Raises [Invalid_argument] for a non-variable. *)

val pp_term : options -> Format.formatter -> term -> unit
(** Display a mathematical term. Successful displays are checked by reading
    them back up to coherent dictionaries. The printer tries parentheses,
    typed binders and readable type annotations before returning a labelled
    preview. A preview does not claim to be source or an exact reading.
    Terms not admitted by the display context's nominal signature receive
    a bounded labelled preview immediately: faithful read-back is impossible,
    including when another declaration has the same printed name. This human
    display shortcut does not apply to {!Round_trip}.

    Every display, here and in {!Round_trip}, charges the work budget
    nothing ({!Work_budget.uncharged}): what a refusal costs to print, or
    whether a type's reading is already known, is no part of the search
    that refused.  It still observes cancellation as it prints and reads
    back, so a computation run under a budget scope that polls for
    cancellation, as {!Search_control.observe} opens, stops a long
    display. *)

val pp_grade : Format.formatter -> World.t -> unit
(** Display a grade by its stable world name. *)

val pp_context : options -> Format.formatter -> term list -> unit
(** Display a variable context as [x:α, y:β]. *)

val pp_thm : options -> Format.formatter -> thm -> unit
(** Display a theorem as [ctx; hyps ⊢ conclusion @ grade], distinguishing
    same-named variables across the whole sequent. *)

val to_string : (Format.formatter -> 'a -> unit) -> 'a -> string
val string_of_type : options -> simple_type -> string
val string_of_term : options -> term -> string
val string_of_thm : options -> thm -> string

(** {1 Human display in a scope}

    Names are shortened only where lookup is unique. A notation declared for
    output only remains available to displays, with its readable counterpart
    used for their internal check. None of these APIs serialises a term. *)

val pp_type_in : options -> Namespace.t -> Format.formatter -> simple_type -> unit
val pp_term_in : options -> Namespace.t -> Format.formatter -> term -> unit
val pp_thm_in : options -> Namespace.t -> Format.formatter -> thm -> unit
val string_of_type_in : options -> Namespace.t -> simple_type -> string
val string_of_term_in : options -> Namespace.t -> term -> string
val string_of_thm_in : options -> Namespace.t -> thm -> string

val annotated_type_in : options -> Namespace.t -> simple_type -> string * Parser.occurrence list
val annotated_term_in : options -> Namespace.t -> term -> string * Parser.occurrence list
(** Human display with resolved occurrences ranged over the accepted text.
    Unreadable fragments and previews have no occurrences; an ambiguous
    reading never supplies misleading links to another term or type. *)

val available_notation : options -> Namespace.t -> term -> (Mixfix.t * string) option
(** For an application of a constant, the readable notation the human display
    in the scope writes its head with, and that display, when the display
    reads back to the term with the term's free variables fixed: what the
    application could be written as instead of naming the constant. The
    notation is the one the display chooses for the whole term, not another
    headed by the same constant that writes only an operand, as [H ≤ G] for
    [subgroup H ∧ H ⊆ G] writes an operand of [H ≤ G ∧ K ≤ G]. [None]
    where no readable notation in scope is headed by the constant, as for an
    output or input declaration alone, where the display writes the constant
    by its name, as it does for an application too short for the notation or
    whose notated display would read ambiguously, and for any other term. *)

val prints_as_section : options -> Namespace.t -> term -> bool
(** Whether the human display in the scope, with the term's free variables
    fixed in place of [options.fixed], writes the term as an operator
    section with a placeholder, [(· ∈ T)] or [(a - ·)], rather than as a
    function: an abstraction whose body is an infix notation's term of which
    the bound variable is exactly one operand, the left one of the outermost
    operator or of a chain of left-associative operators of its precedence,
    or likewise the right one, and nowhere else. It is the structural test
    only, made before any display is read back; it does not hold of a
    function a display limited to ASCII writes, or one that binds a class
    dictionary, or with annotated binders. *)

val available_section : options -> Namespace.t -> term -> string option
(** For a function that {!prints_as_section}, the display the human display
    in the scope writes it as, when it reads back to the term with the
    term's free variables fixed, as every display does: what the function
    could be written as instead of a lambda. [None] for any other term, and
    where the section reads back otherwise, so that the display is a lambda. *)

val diagnostic_term_in : options -> Namespace.t -> term -> string
(** Bounded human observation for a failure report. Oversized output is
    labelled as truncated; a failed read-back is labelled as a preview.
    Neither fallback emits the internal serialisation grammar. *)

module Round_trip : sig
  (** Machine-facing printing for generated source and parser checks.

      With [print_types = false], keep the most readable representation that
      reads back up to {!Dictionary.equal_up_to_coherence}, refining only
      unrecoverable subterms into explicit syntax. Output-only notation is
      checked with {!Notation.readable}; such output need not parse as source
      in a context that deliberately declares that notation output-only.

      With [print_types = true], terms use the exact tagged grammar, including
      quoted names and every type, and round-trip up to alpha-equivalence.
      Types likewise retain their explicit escape where required. This API
      must not be used as a human-display fallback. *)

  val pp_type : options -> Format.formatter -> simple_type -> unit
  val pp_var : options -> Format.formatter -> term -> unit
  val pp_term : options -> Format.formatter -> term -> unit
  val pp_context : options -> Format.formatter -> term list -> unit
  val pp_thm : options -> Format.formatter -> thm -> unit
  val pp_type_in : options -> Namespace.t -> Format.formatter -> simple_type -> unit
  val pp_term_in : options -> Namespace.t -> Format.formatter -> term -> unit
  val pp_thm_in : options -> Namespace.t -> Format.formatter -> thm -> unit
  val string_of_type : options -> simple_type -> string
  val string_of_term : options -> term -> string
  val string_of_thm : options -> thm -> string
  val string_of_type_in : options -> Namespace.t -> simple_type -> string
  val string_of_term_in : options -> Namespace.t -> term -> string
  val string_of_thm_in : options -> Namespace.t -> thm -> string
end
