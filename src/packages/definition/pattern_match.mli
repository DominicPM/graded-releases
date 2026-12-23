(** Compilation of sequential pattern equations into case trees.

    The equations of a function are read in order, the first that matches an
    argument vector giving its value, as Isabelle's [fun] reads them. They
    are compiled into a decision tree whose inner nodes split one variable
    by the constructors of its datatype and whose leaves are the completed
    equations: disjoint, together covering every argument vector, each an
    instance of the first equation that matches it. The tree's term is
    nested case analyses by each datatype's [case_analysis] combinator. The
    proofs here relate that term to the leaves and split goals along the
    tree; none is trusted. *)

open Kernel

(** What a split needs of a datatype: its registry entry, its constructors
    at the split's type in the order its case combinator takes them, that
    combinator if one is declared, and its exhaustion theorem at the type. *)
include module type of Match_tree

val compile : Environment.t -> prefix:int -> ?root:int -> Definition_spec.t -> t
(** [compile environment ~prefix ?root spec] compiles the equations of
    [spec], of which the first [prefix] arguments are fixed parameters, as
    {!fixed_parameters} checks. The
    tree splits the first argument the first remaining equation matches on
    a constructor, or [root] first when it is given. An argument vector no
    equation matches, or an equation no argument vector reaches, is refused
    with {!Refusal.Refused}, naming it. *)

val constructor_name : term -> string

val field_types : int -> simple_type -> simple_type list
(** The first [n] argument types of a function type. *)

val arity_of : Environment.t -> term -> int
(** The number of fields of a constructor constant. *)

val case_operators : Environment.t -> (string * string list) list
(** The case-analysis combinators declared by notation, each with its
    constructors in its argument order. *)

val type_hint : simple_type -> string
(** A short name for a value of a type, when nothing better is known. *)

val internal : string -> bool
(** Whether a variable's name is one no source can write, as a wildcard's. *)

val apart : term list -> string -> simple_type -> term
(** A variable of the given name and type, primed until no variable in the
    list has that name, whatever its type. *)

val apply_path : (term * var) list -> term -> term
(** Apply a leaf's path of splits to a term, outermost first. *)

val leaves_of : tree -> int list

val has_split : t -> bool

val term_of : Environment.t -> simple_type -> (int -> term) -> tree -> term
(** The tree as nested case analyses with the given leaf terms. A split
    whose datatype declares no case combinator is refused with
    {!Refusal.Refused}. *)

val computation : Environment.t -> string -> term list -> int -> term list -> term list -> simple_type -> thm
(** [computation environment operator constructors j branches arguments
    result] is [⊢ operator branches (C_j arguments) = b_j arguments]: the
    combinator's own equation for [C_j], one of the simplifier's rules headed
    by it, applied once. Fails if no such equation computes it. *)

val descend : Environment.t -> tree -> thm -> (int * thm) list
(** [descend environment tree ⊢ l = t], with [t] the tree's term over its
    split variables: for each leaf, [⊢ l' = b], [l'] being [l] along the
    leaf's path and [b] the leaf's term. The work at each split is shared by
    the leaves below it. *)

val cases_over : tree -> term -> (int -> term -> thm) -> thm
(** [cases_over tree phi leaf] proves [phi], in which the tree's split
    variables are free, from [leaf i phi_i] proving each leaf's instance
    [phi_i]; each split is closed by its exhaustion theorem. *)

val cases_with_equations : tree -> term -> (int -> thm list -> thm) -> thm
(** Prove [phi] by the tree's splits without instantiating it: [leaf i
    equations] proves [phi] under the path's equations [⊢ s = C ys],
    outermost first, assumed as hypotheses. *)

val path_equation : thm list -> term -> thm option
(** From a path's equations, [⊢ column = value] for a split column: its own
    equation with each later split substituted. *)

val expansion_limit : int
(** The most instances {!complete_equations} produces for one function before
    it refuses, 4096. *)

val complete_equations : ?control:Search_control.t -> ?limit:int -> Syntax_context.t -> thm list -> thm list
(** [complete_equations syntax equations] takes the conjuncts of [equations]
    as unconditional pattern equations in priority order, an earlier one
    taking precedence over a later one that overlaps it, and returns equations
    that do not overlap. Each is a theorem, an instance of a stated one; no
    ordering of matches is proved, and "first match" is only how the instances
    are chosen for proof search. An equation that overlaps an earlier one is
    split on a variable where the earlier one has a constructor, into its
    instances at every constructor of that variable's type, until none
    overlaps an earlier equation, and an instance that an earlier equation
    covers wholly is dropped. The instances are disjoint, so a rewrite with
    any of them agrees with the earlier equation where one applies, and none
    applies before its arguments are taken apart as far as the earlier
    equations need. Equations without overlaps, and statements that are not
    all unconditional equations, are returned unchanged. A variable facing a
    pattern that is neither a variable nor a constructor, such as a numeral,
    is not split, so equations overlapping there stay overlapping.

    The expansion multiplies across columns and across the constructors of a
    large enumeration. Each instance spends one step of [control], and more
    than [limit] instances (by default {!expansion_limit}) split off in one
    call, those an earlier equation covers and drops among them, are refused with {!Refusal.Refused}, naming the limit. The work is linear in
    the equations and instances apart from the pairwise comparison of each
    equation with the earlier ones. *)

val discharge_guards : ?substitutions:(Kernel.term * Kernel.var) list -> leaf -> Kernel.thm -> Kernel.thm
