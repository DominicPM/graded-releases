(** The replay of a read that preprocessing rewrites through stores
    ([Logic.SMT.Preprocess.Rewrite.read_from]): a read of an array at an index
    walks down the stores of the extended table to the value of a store at the
    index itself, to the value of a constant array, or to the read of the array
    where the walk stops, passing each store whose index is proved different
    from the read's. Each step is a law of the arrays descriptor of the store's
    or constant array's carrier ({!Array_solver}). *)

val walk :
  control:Search_control.t ->
  quotation:Smt_terms.t ->
  term:(int -> Kernel.term) ->
  node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  unequal:(int -> int -> Kernel.thm option) ->
  int -> int -> int -> Kernel.thm
(** [walk ~control ~quotation ~term ~node ~unequal a j result] is
    [⊢ term a (term j) = term result] for the read of the array at the
    position [a] at the index at the position [j] that rewriting walks to the
    position [result]:
    - a store at [j] itself reads its value ({!Array_solver.read_same});
    - a store whose index [i] has [unequal i j], [⊢ ¬(term j = term i)], reads
      the array below it ({!Array_solver.read_other});
    - a constant array reads its value ({!Array_solver.read_constant}, or
      beta-reduction for an abstraction).

    The walk stops at the first read that is [term result]. Refused with
    {!Refusal.Refused} when it cannot reach [result]: a store passed without a proof
    that its index differs, a store not below its array in the table, an array
    with no arrays descriptor, or a read of another node. *)
