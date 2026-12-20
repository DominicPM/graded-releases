(** Structured tactic scripts with source locations. Parsing is independent
    of theorem lookup and execution. No script node can assert a theorem. *)

(** What a modifier does to the bucket it names.  [Flip] adds the reverse
    of each equation and removes the equation, either way round, from the
    rewrites. *)
type polarity = Add | Delete | Only | Flip

type argument =
  | Name of Ident.t * Source.range
  | Fact of Fact_expression.t
  | Term of Source.range
      (** A parenthesised argument. The range includes the parentheses, so
          elaborating it as a term reads [(n, x)] as the pair it spells, as
          in any other term position. *)
  | Bare_term of Source.range
      (** The unparenthesised term of [cases], as in [cases A = ∅]: its range
          is exactly the term, with no parentheses for {!contents} to take
          away. *)
  | Modifier of modifier

and modifier = {
  selector : Attribute.t option;
      (** Which bucket the facts go into. [None] leaves the choice to the
          method, so that [add:] means rewrites for [simp] and rules for the
          classical reasoner, exactly as the bare spelling does in Isabelle. *)
  polarity : polarity;
  safe : bool;
      (** The [!] suffix. A safe rule is one the reasoner may apply without
          risking a proof, which {!Attribute.t} cannot record because a
          theory-level attribute has no such form yet. *)
  facts : Fact_expression.t * Fact_expression.t list;  (** A nonempty sequence of fact expressions. *)
  range : Source.range;
}
(** One [selector? polarity? ":" facts] section of a method call, as in
    [simp add: f g del: h] or [auto intro!: r dest: d]. *)

type t = { node : node; range : Source.range }

and node =
  | Call of Ident.t * argument list
  | Then of t * t
  | Or_else of t * t
  | Try of t
  | Repeat of t

val contents : Source.range -> Source.range
(** The text between the parentheses of a {!Term} argument, for arguments
    such as [(depth 12)] that are read as words rather than as a term. A
    {!Bare_term} has none. *)

type budget = {
  conflicts : int option;  (** A bound on the conflicts of propositional search. *)
  work : int option;  (** A positive work allowance. *)
}
(** The budget options of a solver method. *)

val budget : method_name:string -> admits_conflicts:bool -> range:Source.range ->
  argument list -> (budget, Source.range * string) result
(** Read the parenthesised budget options of the solver method [method_name], [smt] or
    [sat], one syntax for both: [(work n)], a positive work allowance, and when
    [admits_conflicts] holds, as for [sat], [(conflicts n)], a bound on the conflicts of
    propositional search, which may be zero. Each option appears at most once, in
    either order. Any other argument, a count that is not a representable natural or a
    repeated option carries its method-argument diagnostic. Used both by execution and
    by explicit source allowance planning, without elaborating an argument as
    mathematics. *)

val section_words : string list
(** The words that open a rule section, a bucket such as [intro] or a
    polarity such as [add], as in [intro add:]. *)

val unnameable : string list
(** The words no rule set may be named, since a citation could not tell the
    set from them: the built-in theorem attributes, the {!section_words} and
    the fact transformations ({!Fact_expression.transformations}). *)

val parse : ?cancelled:(unit -> bool) -> Source.range -> (t, Diagnostic.t) result
(** [;] applies the right script to every resulting goal, [|] tries an
    alternative, and [try] and [repeat] are prefix operators. Parentheses
    group scripts. Calls accept names, rule sections and parenthesised terms;
    [cases] also takes an unparenthesised term, such as [cases r ≤ h].
    Both positional facts and section facts accept member selection followed
    by any sequence of transformation groups, as in [rules(2)[with h][of x]].
    An untransformed positional selection must touch its name: [rules(2)]
    selects a fact, while [rules (2)] supplies two method arguments.

    A call takes either positional arguments or sections, never both. Mixing
    them cannot be read unambiguously: in [auto simp add: f], the word [simp]
    would be both a bucket name and a fact name, and the grammar has no way to
    prefer one. A section says where every fact belongs, so the restriction
    costs nothing. *)
