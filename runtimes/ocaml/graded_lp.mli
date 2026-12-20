(** Floating-point hints for exact linear programming.

    A bounded dual simplex method on the sparse LU factors of its basis, with
    product-form updates, finds which constraints of a linear programme
    probably carry its certificate: the support of a Farkas combination when
    the programme is infeasible, or the constraints tight at an optimum. Its
    answers are hints and nothing more. Rounding can make one wrong, and an
    export binds {!hint} to a source constant under an oracle mapping, which
    states no semantic contract: whatever the hint, the source search builds
    an exact certificate from it and the prover checks that certificate.

    The work hook of {!Solver_control} bounds the search: each iteration is a
    {!Solver_control.step}, and the arithmetic of an iteration is charged by
    its size. An exhausted allowance or a cancellation propagates from the
    hook unchanged. *)

(** A programme over the variables [0, 1, …]: minimise [cost] subject to
    [rows.(i) · x ≤ bounds.(i)] for each row [i]. Each row and the cost are
    sparse, as pairs of a variable and its coefficient; a variable may occur
    more than once in a row, and its coefficients are then summed. *)
type problem = {
  rows : (int * float) array array;
  bounds : float array;
  cost : (int * float) array;
}

(** What the method found. [Infeasible] gives the rows of a Farkas
    combination with their positive weights, in increasing order of row, and
    [Optimal] the rows tight at an optimal vertex, in increasing order.
    [Unknown] means the method stopped without either: it ran out of
    iterations, or its factors were numerically singular. *)
type answer = Infeasible of (int * float) list | Optimal of int list | Unknown

val solve : ?iterations:int -> problem -> answer
(** Solve a programme, examining at most [iterations] bases (by default
    twenty for each row and variable, and a thousand more).

    A row with one variable is a bound on it, and every other row gets a
    slack variable bounded above by the row's bound. A bound that is missing
    is replaced by an artificial one far from the data, so that every
    variable is boxed and the method starts dually feasible; an answer that
    rests on an artificial bound is re-solved with the box enlarged, and
    such a bound is never reported as a row. The costs are perturbed
    slightly against dual degeneracy. The leaving row is chosen by dual
    Devex pricing and the entering column by Harris's two-pass ratio test,
    falling back to the least index (Bland's rule) after fifty iterations
    without progress. The factors are recomputed every hundred updates and
    whenever an updated column disagrees with its recomputed pivot row.

    A Farkas combination comes from the row of the basis that nothing can
    repair: the bound its basic variable violates weighs 1, and the bound at
    which each nonbasic variable of the row rests weighs the magnitude of
    its entry, each divided by the magnitude of the variable's coefficient
    in the row the bound comes from.

    Raises [Invalid_argument] if [rows] and [bounds] differ in length or a
    variable is negative. *)

val hint :
  ((Graded_rational.natural * Graded_rational.rational) list * Graded_rational.rational) list ->
  (Graded_rational.natural * Graded_rational.rational) list -> bool list * Graded_rational.rational list
(** [hint rows cost] is {!solve} on the rows, each a sparse form with its
    upper bound, and the cost to minimise, read as floating-point numbers.
    It marks the rows of the answer, one mark for each row: those of a
    Farkas combination, those tight at an optimum, or every row when the
    answer is [Unknown]. For a Farkas combination it also gives a weight for
    every row, as a rational: the weight over the largest one, rounded to
    the nearest multiple of [2^-40], so that the same answer always gives
    the same weights; otherwise it gives no weights. A variable too large to
    index an array is left out of its form, which changes nothing but the
    quality of the hint. Each answer is reported through
    {!Solver_control.note}. *)

val route : Graded_rational.natural -> 'a -> 'a
(** [route k evidence] is [evidence], after reporting through
    {!Solver_control.note} that a search took its route [k]: 0 for weights
    from {!hint}, 1 for its rows, and any other for the whole programme. *)
