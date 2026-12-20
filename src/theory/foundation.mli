(** The shared, named logical base of source theory documents. *)
val create : Bootstrap.t -> Theory.t
(** Publish the already checked natural-number, unit and product facts in the
    supplied bootstrap signature. Type-member facts use [type_name.induct] and
    [type_name.cases], as do datatypes declared in source, so [induct] and
    [cases] find them the same way. No axiom is added, no proof is
    deserialised, and independent bootstrap signatures stay distinct. *)

type provenance =
  | Logic
  (** Part of the logic itself: a type or constant of the kernel's initial
      signature ({!Kernel.Signature.initial}), notation of
      {!Logical_syntax}, or a fact each of whose statements is one of the
      kernel's foundational schemas or connective definitions. *)
  | Bootstrap
  (** Supplied by the prover's bootstrap rather than written in a theory:
      the representation types and constants of {!Bootstrap} and the facts
      {!create} publishes, under the prelude's names. *)

val logical : Theory.t -> Documentation.entity -> bool
(** Whether a declaration is part of the logic itself ({!Logic}), decided
    from the kernel's initial signature and the logical syntax alone. A fact
    is sought in the theory given. *)

val provenance : base:Theory.t -> Documentation.entity -> provenance option
(** Where a declaration that no source theory writes comes from, given the
    theory {!create} made, over which the source theories were checked;
    [None] for anything [base] lacks, that is, for what some source theory
    declares. *)
