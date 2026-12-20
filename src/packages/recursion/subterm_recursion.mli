(** Well-founded recursion along the subterms of the arguments, with no
    termination clause.

    A definition that is not structurally recursive may still decrease, in
    every recursive call, at one argument after another: the call matrix of
    {!Termination_search} compares each call's arguments with the input's,
    and its greedy selection chooses a lexicographic order of the arguments
    whose types are recursive datatypes. Each chosen argument is compared
    by the transitive closure of its datatype's subterm relation,
    {!Subterm.find}, so a call may descend to a part at any depth, [n] in
    [f (Suc (Suc n))], or to a value stored in a nested argument, [t] in
    [List.map (λt. Node x (t :: f t)) ts]; there a map of a nested field
    is a {!Recursive_expression.Map}, needing the function only at the
    stored values. The order is

    {[inverse_image (lexicographic (transitive_closure S₁) (… (transitive_closure Sₖ)))
                    (λinput. (x₁, …, xₖ))]}

    and its certificate is built, not searched for: well-foundedness from
    the subterm relations' by the prelude's laws for the three
    constructions, and each call's decrease from the steps of its
    {!Termination_search.descent}, each read off an equation of the subterm
    relation and the guard taking the larger value apart, or from the
    call's being unchanged at an earlier argument. No size of a datatype
    is used. *)

exception No_order of string
(** No lexicographic order of the arguments decreases in every call; the
    call matrix, as {!Termination_search.explain} sets it out, followed by
    each call that is unknown at every argument, as it reads. *)

type plan
(** A chosen order, not yet proved. *)

val plan :
  Environment.t -> tuple:(module Tuple.S) -> fact:(string -> Kernel.thm) -> Well_founded_definition.analysis -> plan
(** The order for an analysed definition, from its call matrix, among the
    arguments with a subterm relation. Raises {!No_order} when there is
    none. Declares nothing. *)

val order : plan -> Kernel.term
(** The order's relation on the tuple of explicit arguments. *)

val define :
  Environment.t -> ?control:Search_control.t -> ?simp:bool -> tuple:(module Tuple.S) ->
  fact:(string -> Kernel.thm) -> Well_founded_definition.analysis -> Well_founded_definition.result
(** [define environment ~tuple ~fact analysis] defines the analysed
    function by {!Well_founded_definition.define_with} along the order of
    {!plan}, proving its obligation by the certificate. Raises {!No_order}
    as {!plan} does, and fails, quoting the call, when a decrease the
    matrix promises cannot be proved; nothing is then declared. *)
