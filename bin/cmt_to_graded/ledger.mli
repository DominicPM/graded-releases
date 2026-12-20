(** Print a deterministic tab-separated ledger of resolved uses in the supplied
    compiler annotations. Each input has been checked against its source. *)
val print : (Cmt_format.cmt_infos * Digest.BLAKE128.t) list -> unit
