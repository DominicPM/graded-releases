(** Functions defined together by well-founded recursion.

    Functions [f₁ … fₘ] whose equations call one another, but do not recurse
    structurally over a group of datatypes declared together, take
    arguments of the same types [A₁ … Aₖ]. They are defined through one
    function computing all their results,

    {[f.internal.mutual : A₁ → … → Aₖ → B₁ × … × Bₘ]}

    with [f] the first, whose one equation is the tuple of the functions'
    case trees, each call [fⱼ a] read as the [j]th component of its result
    at [a]. It is defined by the well-founded package, along the order the
    termination search finds from its calls, or along a [termination]
    clause's; each [fᵢ] is then its [i]th component,
    [fᵢ = λxs. πᵢ (f.internal.mutual xs)], every component being total, so
    no value of any type is chosen. Each function has its completed
    equations, case rule and induction rule, and together they have a
    joint induction rule, from the tupled function's induction at the
    conjunction of their predicates. Everything is proved through the
    kernel, at the grade of the termination proof, the termination
    search's or a [termination] clause's: a classical termination proof
    makes classical equations. *)

exception Different_arguments of string
(** The functions take arguments of different types, which one function
    computing all their results cannot take; the refusal. *)

type analysis
(** The functions' trees and the analysis of their tupled function. *)

val analyse : Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> Definition_spec.t list -> analysis
(** Validate the functions' equations, each read as {!Definition.define_function}
    reads its own, compile each into its case tree, and analyse the
    tupled function as {!Well_founded_definition.analyse} does. The
    functions take no class context and share their type variables; raises
    {!Different_arguments} when their explicit argument types differ.
    Declares nothing. *)

val tupled : analysis -> Well_founded_definition.analysis
(** The analysis of the tupled function, whose calls a termination order
    must decrease along; its explicit arguments are the functions'. *)

val define : Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> fact:(string -> Kernel.thm) ->
  analysis -> Definition.group
(** Define the functions along the order the termination search finds for
    the tupled function, {!Subterm_recursion.define}, raising
    {!Subterm_recursion.No_order} as it does. A failure leaves the builder
    as it was, the tupled function undeclared. *)

val complete : Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> fact:(string -> Kernel.thm) ->
  bound:World.t -> analysis -> Well_founded_definition.prepared -> Kernel.thm -> Definition.group
(** Define the functions along the order of a [termination] clause: the
    tupled function's analysis prepared at that order and the proof of its
    obligation within [bound], as {!Well_founded_definition.finish} takes them. A failure
    leaves the builder as it was, the tupled function undeclared. *)
