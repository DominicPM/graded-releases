(** Reconciling a theorem with a stated term that differs from its conclusion
    only by conversion. *)

val beta_eta : Conversion.conversion
(** Beta-normalise a term and then eta-contract it. *)

val by_conversion : Conversion.conversion -> Kernel.term -> Kernel.thm -> Kernel.thm
(** [by_conversion normalize expected theorem] proves [expected] from a
    theorem whose conclusion agrees with it after [normalize]. The theorem
    itself is returned when the two are already alpha-equal. *)

val by_normal : Kernel.term -> Kernel.thm -> Kernel.thm
(** [by_normal expected theorem] proves [expected] from a theorem whose
    conclusion equals it up to beta and eta conversion. *)
