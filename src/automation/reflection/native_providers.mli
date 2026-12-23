(** The native providers of certified searches, from the generated exports
    with term codecs.

    An export generated with the OCaml option [term_codec] lists each of its
    roots by the qualified name of its source constant and the digest of its
    source term. Each root is registered with {!Native_search} as the
    provider of that search or function: it reads the argument terms, such
    as a search's problem, through {!Term_host}, whose evaluation is the
    kernel's ({!Computation.evaluate_head}), each term once, runs the
    function natively, and writes the certificate or value it finds as a
    term. A numeral, or a constructor application at a type without
    numerals, is read as it stands, without the kernel; the provider says
    how many terms the kernel evaluated, in what time, and how the codecs
    read each function argument ({!Native_search.reading}). The native steps, one at the head of each loop and recursive
    call of the generated search, draw on the allowance the caller requests
    ({!Search_control.bounded_proposal}), apart from the goal's search
    steps; a search that spends it proposes nothing
    ({!Native_search.Allowance_spent}). The kernel's evaluation of the argument terms
    makes at most as many certified rewrites as the allowance grants native
    steps, and raises {!Search_control.Resource_limit} beyond them. Nothing
    here names a library declaration; the exports and their digests say
    what they implement. A provider whose digest no longer matches the library's
    search is stale: its proposals are still checked as any are, but a
    search that only stale providers serve and none of them answers is
    refused, naming the export and the theories whose equations changed,
    rather than run in the kernel ({!Native_search.run}). *)

module type Export = sig
  module Term_codec (T : Term_view.S) : sig
    val equations : (string * string) list
    val roots : T.term Term_view.root list
  end
end
(** An export with term codecs, as the generated code gives one. *)

val register : export:string -> (module Export) -> unit
(** Register every root of the export named [export], the name of its
    generated module, as the provider of its search, with the digests of
    the equations it was generated for, so that a stale provider's refusal
    names the export to regenerate. *)

val install : unit -> unit
(** Register the roots of every export the prover links, once. Proofs on
    several domains may call it at once: one registers while the others
    wait for it. *)

val stale : Algebra_laws.environment -> exports:string list -> string option
(** Why the first stale one of the named exports is stale in the
    environment's theory ({!Native_search.export_staleness}), after
    {!install}. Every method that calls generated code directly asks this
    before its first call, and refuses with the answer. *)
