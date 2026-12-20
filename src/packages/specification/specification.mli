(** Conservative unique specification from a structured presentation and an
    explicit kernel theorem. No parsing or proof search occurs here. *)
val define : Environment.t -> Specification_spec.t -> Kernel.thm -> Kernel.thm
(** Finalise the supplied proof against the unique-existence obligation and
    original signature, then invoke the kernel declaration principle. Failure
    leaves the environment unchanged. The returned theorem states the defining
    property and retains the proof's actual grade and dependencies. *)
