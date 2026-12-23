(** The search for a lexicographic order along which the recursive calls of
    a definition decrease, for a definition that is not structurally
    recursive.

    Each call is compared with the input at each explicit argument, giving
    the call matrix. The call is {e smaller} at an argument when its
    argument there lies strictly inside the input's, as a recursive field
    of a constructor the case analysis has taken it apart into, at any
    depth: [n] in [f (Suc (Suc n))], or [xs] in [f (x # xs) ys]; or as a
    value stored in a nested argument of such a constructor, reached by an
    access path, [f (u n)] at [Limit u], or a member of the argument by
    the guard of a map, [f t] in [List.map (λt. f t) ts] at [Node x ts].
    It is {e unchanged} when its argument there is the input's, either the
    very argument, or an argument the case analysis has taken apart and the
    call rebuilds, which is how an as-pattern reaches the call. Anything else,
    including an argument that a binder or a computation gives, is
    {e unknown}. The comparison is syntactic and reads only the call's
    argument and the constructor equations and memberships that guard it.

    A lexicographic order over arguments exists exactly when the greedy
    selection succeeds: repeatedly choose the first argument at which every
    remaining call is smaller or unchanged, and at least one is smaller,
    then set aside the calls smaller there. Choosing such an argument never
    prevents a later choice, since it only removes calls. *)

open Kernel

(** How a call's argument at one position compares with the input's. *)
type relation =
  | Less  (** strictly inside it *)
  | Equal  (** the same value *)
  | Unknown  (** neither, as far as the case analysis shows *)

type matrix = private {
  positions : (string * simple_type) list;
      (** The explicit arguments, by name and type, in order. *)
  calls : Recursive_expression.call list;
      (** The recursive calls, as {!Well_founded_definition.calls} reads
          them. *)
  entries : relation array array;
      (** [entries.(c).(p)] compares call [c] with the input at position
          [p]. *)
}

val matrix : Environment.t -> tuple:(module Tuple.S) -> Well_founded_definition.analysis -> matrix
(** The call matrix of an analysed definition. *)

val known : Environment.t -> Recursive_expression.call -> Kernel.thm list -> Kernel.term -> Kernel.thm
(** [known environment call guards term]: [⊢ term = t], with [t] the term
    as the case analysis knows it, each constructor application it took
    apart replaced by the value taken apart, inside out, as the matrix
    compares it; [guards] are the call's guards, assumed. *)

val membership_facts : Environment.t -> Kernel.thm list -> Kernel.thm list
(** [membership_facts environment assumed]: the guards [assumed] restated
    by the decompositions among them, as [(t, v) ∈ zip ts us] from [p ∈
    zip ts us] and [p = (t, v)], and the instances there of the membership
    laws registered [[recursion]], [⊢ ∀⋯. member y w ⇒ member a v ∧ ⋯], by
    which a value taken from an operation's result is found stored in its
    source; then the laws instantiated at the memberships those instances
    conclude, as [t ∈ reverse l ⇒ t ∈ l] where a law concludes [t ∈
    reverse l ∨ t ∈ r], and so on for a few rounds. The laws themselves
    are not among the facts, so a search never chains them backwards.
    None without such laws. The descent through a nested argument reads
    its calls' guards with them. *)

val descent : Environment.t -> Recursive_expression.call -> Kernel.term -> Kernel.term -> (Kernel.term * Kernel.term) list option
(** [descent environment call component projection]: when the call's
    [component] is smaller than the input's argument [projection], the
    steps that show it, from the component up to the argument, each a pair
    [(child, parent)] of a value and one it is an immediate part of, a
    recursive field of the constructor the case analysis took [parent]
    apart into or a value stored in a nested field of it. The first child
    is the component as the case analysis knows it, a rebuilt constructor
    application replaced by the value taken apart. [None] when the
    component is not smaller, so the matrix's entry is {!Less} exactly
    when this is [Some]. *)

val select : ?admissible:(int -> bool) -> matrix -> int list option
(** The positions of a lexicographic order along which every call
    decreases, most significant first, from the greedy selection; [None]
    when there is none. Only positions satisfying [admissible], by default
    all, are chosen: a caller excludes those whose type has no well-founded
    relation for the order to use. A definition without recursive calls
    needs no position. Ties go to the lowest position, so the result is
    deterministic. *)

val explain : matrix -> string
(** The call matrix as a table, one row for each call and one column for
    each position, with [<] for smaller, [=] for unchanged and [?] for
    unknown, followed by that legend. *)
