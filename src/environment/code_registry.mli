(** Persistent executable presentations, independent of simplifier rules.
    Entries are hints backed by actual kernel equations. They confer no
    compilation authority: an exporter must reconstruct correspondence and
    termination for its selected implementation. *)

type kind =
  | Plain
  | Structural
  | Well_founded of Kernel.thm
      (** The function recurses on arguments that decrease in a well-founded
          order. The theorem is the package's checked functional induction
          principle, over every explicit parameter, which an exporter proves
          nonstructural recursion terminating by. *)
  | Corecursive of Kernel.thm list
      (** The function is its definition, an application of a codata type's
          unfold to the tuple of its parameters. The theorems are the
          package's checked copattern equations, one observation of an
          application of the function each: the fields a lazy implementation
          presents, read without unfolding the corecursor. *)

(** Where a presentation comes from: the declaration of its constant, or
    equations proved about it and registered with [\[code\]], which
    replace the declaration's presentation for computation and code
    generation alike. *)
type origin = Declaration | Code_equations

type entry = private {
  symbol : Kernel.constant Kernel.symbol;
  constant : Kernel.term;
  presentation : Match_spec.t;
  equations : Kernel.thm;
  kind : kind;
  witnesses : Kernel.thm list;
  origin : origin;
  oracle : bool;
      (** The constant is an untrusted oracle, declared with [\[oracle\]]:
          its equations give a reference value, and an export may replace
          it by any code of its type, so no checked reflection interface
          may reach it. *)
}

val make : ?origin:origin -> ?oracle:bool -> Kernel.signature -> presentation:Match_spec.t -> equations:Kernel.thm ->
  kind:kind -> witnesses:Kernel.thm list -> entry
(** Check the declaration identity, presentation types, equation heads and
    nominal membership of every retained theorem, that defining equations are
    closed, that the functional induction principle of a well-founded entry
    is closed, and that each copattern
    equation of a corecursive entry is closed and observes an application of
    the function. No assertion about the operational meaning of [kind] or
    [witnesses] is trusted. [origin] is [Declaration] and [oracle] false
    unless given. *)

val validate : Kernel.signature -> entry -> unit

(** Code equations that present a class-constrained constant at one
    instance: each left side applies the constant to the same closed
    dictionaries, exactly its declared dictionary prefix, and then to
    variables and constructor patterns. They present the constant only
    where it is applied to those dictionaries, ahead of any other
    presentation there, and leave it unchanged at every other instance. *)
type instance = private {
  instance_symbol : Kernel.constant Kernel.symbol;
  call : Kernel.term;  (** The constant applied to the dictionaries. *)
  instance_equations : Kernel.thm;
}

val make_instance : Kernel.signature -> call:Kernel.term -> equations:Kernel.thm -> instance
(** Check that [call] is a constant of the signature applied to closed
    arguments, and that the equations are closed, admitted and unconditional,
    each with a left side applying [call] to further arguments. *)

type t
val empty : t
val entries : t -> entry list
val find : t -> Kernel.constant Kernel.symbol -> entry option
val register : t -> entry -> t
(** Repeated registrations of the same entry coalesce. Code equations
    replace a declaration's presentation of their constant, whichever is
    registered first, and an oracle stays one; any other two entries at one
    declaration identity conflict, and fail rather than depending on import
    order. *)

val code_equations : t -> Kernel.constant Kernel.symbol -> Kernel.thm option
(** The code equations registered for a constant, which replace its
    declaration's equations wherever it is computed. *)

val register_instance : t -> instance -> t
(** Repeated registrations of the same equations coalesce; two different
    sets of code equations at one constant and dictionary prefix conflict. *)

val instances : t -> Kernel.constant Kernel.symbol -> instance list
(** The instance code equations registered for a constant, at every
    dictionary prefix, in registration order. *)

val merge : t list -> t
(** Executable declarations remain whole through private imports: their
    equations may be dependencies of a public function. Lookup by a written
    name still goes through the theory's namespace. Code equations take
    precedence over a declaration's presentation as in {!register}, and
    instance code equations are joined as in {!register_instance}: the join
    is that of registering each registry's entries and then its instance
    code equations in turn, and the conflict refused is at the least symbol
    of the first registry to conflict, among its entries and then among its
    instance code equations. *)
