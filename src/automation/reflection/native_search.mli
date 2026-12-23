(** Native providers for certified search.

    A registration handled by {!Reflective_search} names an untrusted
    [search] constant. A native provider computes the same search outside
    the kernel: given a problem term, it decodes it, runs native code and
    encodes the certificate it finds as a term. It carries no authority:
    whatever it proposes is checked by the caller, as {!Reflective.reconstruct}
    checks a certificate the kernel computed, so a provider can only make a
    proof faster, never establish one.

    A provider is registered under the qualified name of the search
    constant it implements, with the {!digest} of that constant's equations
    when it was generated. The digest decides only the order in which
    providers are consulted and what a refusal says: a provider generated
    for other equations than those the proof's theory gives the constant is
    still consulted, and its proposals are checked as any are; when only
    such providers serve the search and none is accepted, the search is
    {!Stale}, an out-of-date build rather than a failed search, and is
    refused with the export to regenerate. Nothing here names a
    library declaration: providers are registered by generated code. *)

type reading = {
  evaluated : int;  (** The argument terms the kernel evaluated for the provider. *)
  seconds : float;  (** The time reading the argument terms took, those evaluations included. *)
  notes : string list;  (** How the arguments were read, in order, such as a function read whole. *)
  reports : string list;
      (** What the native code reported of its work, in order, such as which
          way it went: whatever it gave {!Solver_control.note}. *)
}
(** How a provider read its arguments, the part of its time spent outside
    its native code, and what that code reported. *)

exception Allowance_spent of string
(** Raised by a provider whose native steps spent the allowance it was
    granted, with the reason. *)

val default_allowance : int
(** The native steps a provider is granted when its caller names no
    allowance: one billion, minutes of native work, so that an ordinary
    instance needs no option. The caller's time limit and cancellation
    still bound it. *)

type provider = allowance:int -> Computation.environment -> Tactics.goal -> Kernel.term list -> Kernel.term * reading
(** Compute the value of the function a provider implements at closed
    argument terms, as a term, in the goal's environment, taking at most
    [allowance] native steps, raise {!Allowance_spent} when it spends them, or
    refuse with another reason ({!Refusal.Refused}). A runtime fault of the native code,
    [Invalid_argument], [Not_found] or [Division_by_zero], is taken as such a
    refusal. Reading the
    arguments through the kernel is bounded by the same [allowance], in
    certified rewrites. A search takes its problem last, after the values
    of any options, and its value is the proposed certificate. It says how
    it read the arguments. *)

val register :
  export:string -> search:string -> digest:string -> equations:(string * string) list -> provider -> unit
(** Register a provider from the named export for the search constant of a
    qualified name, whose equations had the given digest when the provider
    was generated, with the export's table of the digest of each constant's
    own equations then ({!equation_digests}), which may name constants other
    searches of the export reach. A constant keeps one provider for each
    digest, as an export at each instance of a class-generic search gives:
    a later registration for the same constant and digest replaces the
    earlier one. *)

val record : export:string -> (string * string) list -> unit
(** Record the table of {!equation_digests} that an export was generated
    with, replacing the one it had; {!register} records its export's. *)

val unregister : string -> unit
(** Remove the provider of a search constant, if any. *)

val digest : (string -> Kernel.thm list) -> Kernel.term -> string
(** The BLAKE2b-256 digest, in hexadecimal, of a search term, a constant at
    its actual type applied to any dictionaries, together with the
    equations of every constant it mentions and, transitively, of every
    constant they mention: the equations [f.simps] of a function, [f.def]
    of a definition, [f.spec] of a specification and [d.unfoldings] of an
    instance, read through the given lookup as
    {!Computation.environment.definitions} reads them. Constants are visited
    in order of first mention and written with their actual types, so that
    the digest changes exactly when the search term or an equation it can
    compute with changes. A constant without equations, such as a
    constructor, contributes its name and type alone. Terms are written
    whole, bound variables by name, as the digests that generated providers
    carry were computed. Each equation is written once while it lives and
    reused by every later digest, and a digest charges no work budget
    ({!Work_budget.uncharged}): it is a function of the equations, not of
    the request asking for it. *)

val equation_digests : (string -> Kernel.thm list) -> Kernel.term -> (string * string) list
(** Each constant with equations that {!digest} reaches from a search
    term, in order of first mention, with the BLAKE2b-256 digest, in
    hexadecimal, of its own equations as {!digest} writes them: what an
    export records, so that a provider generated for other equations can
    say whose changed. A constant without equations, such as a primitive,
    is left out. A constant with code equations has a second entry, its name
    followed by a remark in parentheses, for its declaration's equations
    alone, which are all that a theory before the code equations has. *)

val export_staleness : Algebra_laws.environment -> export:string -> string option
(** Why the export of that name was generated for other equations than the
    environment's theory gives the constants it records, if so: its
    constants whose equations changed, the theories declaring them, and the
    command that regenerates the export. The export's table is the one
    checked in beside the generated module ([NAME.equations]), or the one its
    registered providers carry; an export without either cannot be compared
    and says [None], as does one whose constants the theory has none of.
    Each declaration of a constant is compared once, whichever proof asks,
    so that a theory checked again after an edit is compared afresh. Charges
    no work budget. Prefer {!Native_providers.stale}, which installs the
    providers first. *)

val tolerate_stale_exports : unit -> unit
(** Make {!export_staleness} say [None] from now on in this process, which
    is about to regenerate or compare the exports: loading the library they
    are generated from may need proofs that call the stale ones, whose
    answers the kernel checks as ever. *)

val stale : Computation.environment -> search:Kernel.term -> string option
(** Why no provider registered for a search constant, specialised at any
    type, was generated for the equations the environment gives it, if one
    is registered and none was: the export, the constants whose equations
    changed and the theories declaring them, and that the export is to be
    regenerated, by [make regenerate-exports EXPORT=export], and the prover
    rebuilt. Such a provider is still consulted
    ({!propose}). [None] when a provider is current or none is
    registered. *)

type 'a outcome =
  | Proposed of 'a * reading
      (** What the first provider whose proposal was accepted proposed, as
          accepted, with how it read its arguments. *)
  | Unregistered  (** No provider is registered for the constant. *)
  | Unavailable of string
      (** Why no registered provider's proposal was accepted, where one was
          generated for the equations the environment gives: each refused
          the problem, failed or proposed what was not accepted, and each
          generated for other equations is said to be. *)
  | Exhausted of string
      (** A provider ran and spent its allowance, with the reason; no
          provider after it is consulted. *)
  | Refused of string
      (** No proposal was accepted, and the provider generated for the
          equations the environment gives proposed what was not: the
          function's own value, with why it was refused. Providers after it
          are still consulted first. *)
  | Stale of string
      (** No proposal was accepted, and every provider was generated for
          other equations: the build is out of date. Says which export, whose
          equations changed in which theories, that the export is to be
          regenerated, by [make regenerate-exports EXPORT=export], and the
          prover rebuilt, and why each provider's
          proposal was not accepted. *)

val propose :
  allowance:int -> accept:(Kernel.term -> 'a) -> Computation.environment -> Tactics.goal -> search:Kernel.term ->
  Kernel.term -> 'a outcome
(** Consult the providers of a search constant, specialised at any type,
    for a problem, granting each [allowance] native steps. A search applied
    to arguments after its dictionaries, such as the values of its options,
    is served by the constant's providers given those arguments before the
    problem. They are consulted in order: first the one generated for the
    equations the environment gives the constant, then
    the others, most recently registered first, until [accept] accepts a
    certificate one proposes, raising a refusal with its reason when
    it refuses one. Records each outcome, and how each provider read the
    problem, in the method trace. Cancellation and resource limits,
    [accept]'s among them, propagate unchanged. *)

val evaluate : allowance:int -> Computation.environment -> Tactics.goal -> Kernel.term -> Kernel.term outcome
(** Consult the providers of the head constant of a closed application, the
    constant with the dictionaries it is applied to first, for its value
    at the remaining arguments, in the order {!propose} consults them,
    granting each [allowance] native steps, and take the first value one
    gives. The value is untrusted data, as a proposed certificate is: a
    reader states it in a theory, where the kernel checks it. *)
