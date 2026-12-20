(** Datatype eliminators: the case-analysis combinator [T.case] of a
    registered datatype, and what makes it usable.

    The eliminator [T.case f1 ... fk : T → α] takes one function for each
    constructor, of that constructor's arguments in declared order, and gives
    [f_i args] at [c_i args]. Every datatype in the registry has one: the
    datatype package and the primitive numbers and unit specify it from the
    recursion theorem ({!specify}), and the product, whose eliminator is
    [Prelude.Product.uncurry], defines it by projections ({!make}).

    {!register} then gives an eliminator its case-analysis notation
    [T.case_analysis], through which case expressions and patterns over the
    type compile and print, makes its equations simplification rules and
    registers it as code. Nothing here extends the kernel beyond the one
    specification {!specify} makes. *)

open Kernel

(** An eliminator together with its equations as the simplifier reads them:
    the branch variables [f1 ... fk] and, for each constructor in declared
    order, its equation before it is generalised over them. *)
type t = private {
  eliminator : Datatype_registry.eliminator;
  branches : term list;
  opened : thm list;
}

val make : combinator:term -> branches:term list -> opened:thm list -> t
(** The eliminator [combinator] with the given branch variables and opened
    equations, which are generalised over the branches for its registry
    entry. *)

val name : Ident.t -> Ident.t
(** [name T] is [T.case], the name of the eliminator of the datatype [T]. *)

val specify :
  Environment.t -> datatype:Ident.t -> constructors:(string * Datatype_registry.arg list) list -> ty:simple_type ->
  recursion:thm -> result_ty:simple_type -> t
(** [specify environment ~datatype ~constructors ~ty ~recursion ~result_ty]
    introduces [T.case] for the datatype [T] of type [ty], whose
    constructors, named by their canonical names, take the given arguments
    in declared order and whose recursion theorem [recursion] has the
    result type variable [result_ty].

    The equations are stated with names a reader, and code generated from
    them, can follow. The function for a constructor is named [if_] and
    the constructor in lower snake case, [if_nothing] for [Nothing] and
    [if_read_memory] for [ReadMemory]: the prefix keeps every such name
    clear of the reserved words of the source and of the languages code is
    generated in, which a constructor such as [True] or [Type] would
    otherwise spell, and of a constant named as the constructor is. A
    constructor's arguments are named by their types: a type variable by
    its ASCII spelling, [a] for [α], any other field by the initial of its
    type constructor, [n] for [nat], and a recursive argument by the
    initial of the datatype, so that [Cons] has the arguments [a] and [l].
    A name several arguments of one constructor want, or one a function or
    the datatype's own name has, is numbered in each place it is wanted, by
    the least number from 1 that spells no other name, as the [t1] and [t2]
    of a node. A function's name is likewise numbered when two constructors
    give the same one, as [ABC] and [Abc] do.
    It is the function the recursion theorem provides for the functions
    [f_i] that ignore the recursive results, introduced by unique
    specification: one instance of the recursion theorem and one rule for
    each constructor, with no step comparing two constructors, at the grade
    of [recursion]. Fails if [T.case] is already declared. *)

val documentation : datatype:Ident.t -> Datatype_registry.eliminator -> string
(** The Markdown documentation of the eliminator of the datatype
    [datatype]: what it eliminates, that it takes one function for each
    constructor in declared order, and its equations as [T.case.simps]
    states them, under the names {!specify} gives their variables. *)

val register : Environment.t -> datatype:Ident.t -> Datatype_registry.t -> t -> unit
(** [register environment ~datatype entry eliminator] gives the eliminator of
    the registered datatype [entry], named [datatype], its case-analysis
    notation [T.case_analysis] over the constructors in declared order, adds
    its opened equations to the simplifier, and registers it as code, a
    function defined by one equation for each constructor. *)
