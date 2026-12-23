(** A checked theorem together with untrusted presentation information. The
    annotation can name branches but cannot create or discharge obligations. *)
type cases = Continuation of string list | Induction of {
  predicates : int;
  branches : Proof_case.t list;
}
(** Induction premise roles are recorded before predicate instantiation. *)

type t = private {
  theorem : Kernel.thm;
  cases : cases option;
  general : Kernel.thm option;
  renamed : (string * string) list;
}
(** [general] is the fact as stated, when [theorem] is an instance of it
    made only for one use, as {!specialise} makes. [renamed] pairs the name
    a universal parameter was written with and the name it now has, for each
    outer universal that {!transform} had to name apart from the variables
    of the proof or of its result; a parameter not renamed is not listed. *)

val restore : theorem:Kernel.thm -> cases:cases option -> general:Kernel.thm option -> renamed:(string * string) list -> t
(** The value with exactly these parts, as a theory image recorded one made
    by the operations below. *)

val make : Kernel.thm -> t
(** A theorem without branch names. *)

val theorems : t list -> Kernel.thm list
(** The theorems of annotated values, in order. Traversal charges the active
    work budget. *)

val case_names : t -> string list option
(** The branch names of a continuation or induction rule, if it has them. *)

val name_continuation : string list -> t -> t
(** Name the trailing alternatives of a continuation rule. Names must be
    nonempty, and a name may repeat only over adjacent alternatives, which
    it names as one group, as a function's case rule names the completed
    instances of one equation; preceding premises must not mention the
    quantified result. Reject an incompatible rule, including an already
    fixed result. *)

val name_cases : string list -> t -> t
(** Rename a continuation or induction rule's branches, as
    {!name_continuation} admits names. Infer the number of induction
    predicates from the rule and retain each premise's role. *)

val specialise : (Kernel.thm -> Kernel.thm) -> t -> t
(** Instantiate a fact for one use, as resolving a class law's dictionaries
    at a goal's does, keeping the fact as stated in [general] for a use the
    instance does not fit. Names are kept as {!map} keeps them. *)

val general : Kernel.thm -> t list -> Kernel.thm option
(** [general theorem values]: the fact as stated of the value among
    [values] whose theorem is [theorem], if it was specialised. Traversal
    charges the active work budget. *)

val map : (Kernel.thm -> Kernel.thm) -> t -> t
(** Transport through instantiation, premise discharge or context export.
    Preserve names only while the annotated rule structure survives.
    Use [make] after transformations that rewrite or reorder branch bodies.
    The result is no instance made only for one use, so has no [general]. *)

type isolated = {
  subject : Kernel.thm;  (** the fact's theorem *)
  others : Kernel.thm list;  (** the theorems of the facts transformed with it, in order *)
  written : Kernel.term -> string;
      (** [written variable]: the name the outer universal [variable] of
          [subject] or of one of [others] was written with, for naming a
          parameter to a reader; the name of any other variable *)
}
(** A fact's theorem, ready to be transformed: the outer universals of it
    and of the other facts have names no source can write and no
    transformation can rename apart from the proof's variables or from each
    other, so each is recognised in the result wherever it went. *)

val transform : fixed:Kernel.term list -> ?others:t list -> ?cases:bool -> (isolated -> Kernel.thm) -> t -> t
(** [transform ~fixed ~others transformation value] applies a transformation
    that may name universals apart, as every instantiation, premise
    discharge, simplification and rewrite of a fact does, and keeps each
    outer universal that comes through known by the name it was written
    with: [where] addresses a fact's parameters by those names, which the
    proof's variables cannot change, however many transformations came
    between. A universal of the result is named as it was written unless
    the result has a variable of that name, and is then primed until it is
    free; a variable of the proof that the result does not mention is no
    reason to rename it. A universal that the transformation opened as a
    variable and left in the result's context, as a class dictionary that
    its fact quantifies without using, is taken for a variable of the
    proof's [fixed] ones at its type when the result says nothing about it,
    the one written with its name preferred, and is otherwise named as it
    was written, so that no name used during the transformation is left in
    the result: a variable the result states something about is named
    apart from the proof's variables, one it does not keeps its name, which
    the proof's variable of that name and type, the one it may become when a
    later fact settles its type, has. [others] are facts the
    transformation combines with the value, such as those an [OF] supplies,
    whose universals it may quantify again. A result of the same shape keeps
    the value's case names unless [~cases:false]. The result is no instance
    made only for one use, so has no [general]. *)
