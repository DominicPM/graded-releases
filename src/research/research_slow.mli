(** The compact account of slow checking that a research receipt carries.

    {!Graded.Slow_proof} judges a check's measurements and writes the hints;
    this module gives the same judgement as short JSON entries, so that an
    agent reading a receipt sees at once which declarations were slow and what
    to do without paging the hints. *)

val entries : theory:Graded.Theory_name.t -> uri:string -> Graded.Slow_proof.limits -> Graded.Slow_proof.report ->
  Graded_wire.Json.t list
(** One entry for each slow declaration, slowest first, then one for the
    theory when it is slow as a whole. Every entry has [theory], [uri],
    [kind] ([declaration] or [theory]), [line] from one, [seconds], [share] of
    the theory's total, [severity] ([slow] or [verySlow]) and [advice]:
    [closing_call], [spread] or [outside_methods] for a declaration, which
    adds [declaration] (its first line), [methods] (the methods its proofs
    called and the engines they entered, sorted, as
    {!Graded.Theory_document.timing.methods} names them), and for a call
    [method], [methodLine], [methodSeconds], [steps] and [stepBudget]; and
    [split_theory] for a theory, which adds [slowDeclarations] and [sections],
    each [{title, firstLine, lastLine, seconds}]. Nothing else is measured:
    no entry is made for a check that measured nothing. *)

val of_receipts : Graded_wire.Json.t list -> Graded_wire.Json.t list
(** The entries of every file's receipt, in order, as a batch's [slow]. *)
