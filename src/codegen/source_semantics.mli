(** The checked meanings an export implements, identified by digest.

    An export's code depends on what its planned constants mean, on the
    statements of the equations it was generated from and on the laws of the
    mappings and operations it consumes; it does not depend on how any of
    them was proved, on documentation, or on the rest of the theories that
    declare them. The digest identifies exactly that and confers no
    certification. *)

val digest : ?configuration:string -> Graded.Theory.t -> Plan.t -> string
(** The BLAKE2b-256 digest, in hexadecimal, of the [configuration] text that
    selected the export, when given; of the roots, which are each planned
    constant followed by the hypotheses and conclusion of each of its
    selected equations, in plan order, and then those of every consumed
    mapping and operation law; and of every declaration the roots reach in
    the theory's signature, in name order. A constant is recorded by its
    generic type and the statement and grade of its definition or unique
    specification, a type constructor by its representation constant and
    laws, and what these mention is reached in turn, as the kernel
    fingerprints a declaration's meaning. Terms are digested by structure,
    bound variable names included, so the digest does not depend on how they
    are shared in memory, and so not on whether a theory was checked from
    source or loaded from its image. Proofs, theorem names, documentation,
    source positions and declarations nothing reaches never enter: a proof or
    a lemma added to a source theory leaves the digest unchanged, while any
    change to what the code implements changes it. *)
