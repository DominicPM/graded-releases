(** The arrays that present a selected array presentation in generated
    OCaml.

    OCaml values are shared freely, so an array updated in place would change
    every other holder of it. A generated unit that presents arrays natively
    declares one support module. When {!Functional_ownership} finds that the
    program uses every value holding an array once, and that no root takes
    one from its caller, the module is [Linear_array], whose arrays are
    updated in place: a plain array of slots and the length of its entries,
    each access testing its index against the length. Otherwise it is
    [Persistent_array], whose arrays reroot: every version stays a valid
    value, and the version most recently read or built holds the shared
    entries, so a computation that only ever uses its latest version reads,
    writes and appends in constant time. Either
    module's arrays are not used from two domains at once. These are target
    assumptions, not consequences of the checked array laws. *)

type representation =
  | Persistent  (** [Persistent_array], for a program that may share an array. *)
  | Linear  (** [Linear_array], updated in place, which can also copy an array. *)

val module_name : representation -> string
(** The support module's name. *)

val path : representation -> string -> string list
(** The absolute path of one of the module's items, such as [of_list]. *)

val owned_items : string list
(** The items a persistent array module adds for arrays that a root's call
    owns: [owned_of_list] and [owned_make], which build an array owned by
    the running call, [owned_set] and [owned_push], which first take the
    running call's own copy of an array it does not own, and [owning],
    which computes a root's body as one call. *)

val implementation : ?step:string -> ?reads:bool -> ?defaults:bool -> ?owned:string list -> representation -> string
(** The module with its signature, for a generated implementation.
    [step] is an already validated and scoped [unit -> unit] value path.
    When supplied, construction, traversal and a linear array's [copy]
    poll it for each entry they visit, and persistent rerooting for each
    difference it descends.
    A persistent fold takes an exactly sized snapshot before calling its
    combiner, which may read or update another persistent version of the
    same array, and monitored persistent traversal restores the requested
    version after each hook: a hook may itself read another version in the
    same domain without changing the traversal's values or adding polls in
    the non-reentrant case. Exceptions propagate; no hook runs between the
    mutations that reverse one rerooting link. Without it, ordinary output
    is unchanged.

    [owned] lists the {!owned_items} the generated code uses, which a
    persistent module then provides. A version built by [owned_of_list]
    or [owned_make], or copied by [owned_set] or [owned_push], belongs to
    the call of a root running in its domain: while that call is live,
    [set], [push] and those two update it in place and return it. A call
    is live from the entry of its root's [owning] until it returns or
    raises, except while a root entered within it runs, so a version
    reaching a root's caller, or code that a root's call runs and that
    enters another root, is never changed again. [owned_set] and
    [owned_push] copy a version the running call does not own, polling
    for each entry they copy, and fall back to [set] and [push] outside
    any call. Every other operation, and every update of a version no live
    call owns, keeps every version, as without [owned]. The generated code
    builds and claims arrays only where {!Functional_ownership} shows that
    no other holder can observe the update. *)

val interface : representation -> string
(** The module's signature, for a generated interface. With [reads], the
    {!implementation} also provides [within], whether an index is below the
    length, and [entry], the entry at such an index, for a read whose
    absence is tested at once. A linear array's [entry] does not test the
    index again, so only the generated code, which tests [within] just
    before, may call it: the interface provides neither. With [defaults],
    the implementation also provides [entry_or], the entry at an index or a
    given value at or beyond the end, for a read whose entry is taken at
    once and whose absence gives a value already at hand; the interface
    does not provide it either. *)
