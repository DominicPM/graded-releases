(** Where a range of a theory's earlier source now lies, for display.

    When a recheck leaves a theory's interface unchanged
    ({!Theory_interface}), the loader keeps publishing the theory it checked
    before, so that its importers are not checked again; what they hold,
    such as the origins of the facts they use and the places their names
    refer to, still lies in that earlier source. The loader records that the
    earlier source is succeeded by the new one, and a range shown to a
    client is moved to the command with the same anchor
    ({!Command_anchors}) in its successor. Nothing in checking reads ranges
    this way: proofs see the theory the importers joined. *)

val succeed : earlier:Source.t -> later:Source.t -> unit
(** Record that [later] succeeds [earlier]: a later record for [earlier]
    replaces this one. The record lasts as long as [earlier] does. *)

val forward : Source.range -> Source.range
(** The range in the source that succeeds its own, at the command with the
    same anchor and the same position relative to it; the range itself
    when its source has no successor, or when the successor has no such
    command or the range does not fit it. *)
