(** Per-theory isolated OCaml sessions. Imported modules initialise afresh in
    canonical order using checked declaration-context snapshots. Ancestor proof
    calls are not replayed; only this theory's commands share mutable state. *)
val backend : ?timeout:float -> Ml_compile.config -> Graded.Theory_document.backend
(** Modules and methods are visible only in their own theory and descendants.
    Antiquotations retain original nominal kernel objects. Every method result
    is reconstructed and finalised by the host kernel. Sessions, services and
    artifacts are owned and closed by the theory's checking domain. *)
