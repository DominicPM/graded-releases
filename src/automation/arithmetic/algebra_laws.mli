(** The laws the arithmetic methods compute with, found among the facts the
    library registers [[algebra]] rather than by name.

    The operations are the prelude's: those of [Prelude.Operations] and the
    comparisons of [Prelude.Order].  A law's facts are the registered ones
    that hold at the carrier, each specialised to the dictionaries of its
    own class there, and that mention no operation the law does not; which
    of them proves the law is found by trying them, so the library is free
    to organise its algebraic hierarchy as it likes. *)

open Kernel

(** {1 What the methods compute with} *)

type cache
(** The laws already established in one environment, by their statements.
    Shared snapshots retain at most 256 theorem variants and refused
    attempts together, including proofs of the same statement in
    incompatible nominal signatures. A full cache
    is reset before another insertion; eviction only repeats proof work. *)

val cache : unit -> cache
(** A cache with nothing established.  The domains that check proofs at
    once may share it. *)

val forget : cache -> unit
(** Drop every law the cache has established, as a full cache does before
    another insertion: later requests prove them again. Safe while other
    domains use the cache. *)

type environment = {
  signature : signature;
  resolve : scope:(string * simple_type) list -> simple_type -> term option;
      (** The canonical dictionary of a class type, as the elaborator would
          insert it for the given fixed variables. *)
  is_class : simple_type -> bool;
      (** Whether a type is a class's dictionary type. *)
  is_constructor : string -> bool;
      (** Whether a constant, by its canonical name, is a constructor that
          patterns take apart, of a datatype or a codata view: a value it
          builds is data, which its laws of distinctness and injectivity
          tell from other values. *)
  facts : string -> thm list;
      (** A prelude fact by its canonical name, or [[]] when the theory does
          not have it.  In the {!field-ancestry} environment, a fact no
          import makes visible is found too where it is a constant's own
          equations, such as a datatype's [case] equations or an instance's
          unfoldings, which belong to the constant. *)
  laws : thm list;
      (** The facts registered [[algebra]]: laws of the operations, generic
          over the dictionaries of their classes. *)
  simplifier : Simp.simpset;
      (** The theory's simpset: its dictionaries let a class law be
          specialised, and its rules evaluate closed natural exponents. *)
  dictionaries : Dictionary_matching.dictionaries;
      (** The class operations, coercions and instance equations, with which
          the goal's dictionaries are made canonical and a law proved over a
          class's dictionary variable is carried to an instance; and a goal's
          sort coherence premises, so that a law registered at one class of a
          sort meets the same operation reached through another. A law proved
          with such a premise has it as a hypothesis, and {!recall} does not
          keep it. *)
  show : term -> string;
  show_type : simple_type -> string;
      (** How the goal's terms and types are printed in a refusal: as the
          goal's own display prints them, with its variables fixed, so that
          their dictionaries stay hidden. *)
  control : Search_control.t;
  established : cache;
      (** The laws established in this environment, which belongs to the
          [laws] it was made with and to no others. *)
  ancestry : environment Lazy.t option;
      (** This environment widened to the whole loaded ancestry: the laws
          registered [[algebra]], the instances, the dictionaries' equations
          and the simpset of the theories that no import makes visible joined
          to its own, with {!ancestral} [established] as its cache; [None]
          when it is that already.  The methods a proof invokes do not use
          it; the numeral evaluator does ({!with_ancestry}). *)
  hidden : unit -> (string * thm list) list;
      (** The theories of the loaded ancestry that no import makes visible,
          nearest first, each with the laws it registers [[algebra]]: where
          a refusal looks for the owner of a law the visible ones do not
          give ({!missing_law}). Empty where the environment is its ancestry
          already. *)
  explain : scope:(string * simple_type) list -> simple_type -> string option;
      (** Why a class's dictionary type has no dictionary here, as
          resolution says, naming an instance that the ancestry declares
          but no import makes visible; [None] when it has one. *)
}
(** What the arithmetic methods [ring], [bitwise], [evaluate], [arith] and
    [omega] compute with: the theory's operations, laws and display. *)

val ancestral : cache -> cache
(** The cache kept beside one for the same theory's laws widened to its
    ancestry, made when first wanted and forgotten with it. *)

val with_ancestry : environment -> environment
(** The environment's {!field-ancestry} under the environment's own
    [control], or the environment itself when it has none: a caller's
    budget and cancellation bound the ancestry's arithmetic too.  Closed
    numeral arithmetic is certified by laws such
    as [numeral (Num.mul m n) = numeral m ⋅ numeral n], which belong to the
    numerals as a constant's equations belong to the constant: a client need
    not import the theory registering them for its arithmetic to be
    evaluated, provided that theory is in its ancestry. *)

val guard_callbacks : Callback_guard.scope -> environment -> environment
(** Compose this algebra view with other callbacks in the same currently active
    lexical guard scope. The view and its callbacks must not escape that scope. *)

val protect_callbacks : environment -> (environment -> 'a) -> 'a
(** Run under guarded poll/trace, dictionary-resolution, class, fact, display
    and lazy hidden-diagnostic callbacks. Foreign exceptions retain their exact
    identity across owned proof-refusal handlers, even when their messages or
    exception constructors collide with local failures. The worker shares the
    original request counter and trace policy; only this lexical owner unwraps
    its own faults, and no global callback is installed.
    The guarded view is invocation-local and must not be retained as a cache
    or completed request. Kernel evidence and nominal cache ownership are
    unchanged. *)

type attempt = {
  simplifier : Simp.simpset;
  fixed : thm list;
  candidates : thm list;
}
(** What {!establish} proves a law from, beside its statement: the
    simplifier, compared as {!Simp.same_without_rewrites} compares, and the
    facts, compared by identity. *)

val recall :
  environment -> bound:World.t -> ?attempt:(unit -> attempt) -> term -> (unit -> thm option) -> thm option
(** [recall env ~bound ?attempt statement prove] is a theorem of the
    statement within the grade [bound], established before in [env] or by
    [prove ()]. Where [prove] is the proof from [attempt ()], an attempt
    that established nothing, its count spent or its search refused, is
    recalled too: the same attempt within the same grade, in the same
    signature and under the same dictionaries, refuses at once.  Only a
    theorem without hypotheses and without context variables beyond those free
    in [statement] is kept: assumptions and extra inhabitance dependencies
    need not hold in another goal. A callback returning a theorem of a different
    statement, outside the signature, or beyond the bound raises
    {!Internal_error.Violated}. Of those established before, the least
    graded is reused, and a theorem is kept beside them unless one is at
    most as graded, so that a classical proof established first does not
    stand in later for an intuitionistic one. One is reused only if
    [env]'s signature admits it: a theory's snapshots share their cache,
    so a check resumed from an earlier snapshot, whose later declarations
    are made afresh, finds there theorems resting on the declarations it
    replaced. The proof charges neither work ({!Work_budget.uncharged})
    nor the request's search steps: it draws on a count of its own
    ({!Search_control.detached}), and a proof that spends it establishes
    nothing. A law is a function of the environment's laws and the
    statement asked for, and a method is charged alike whether an earlier
    one established it or not. *)

(** {1 What a refusal adds} *)

val missing_law :
  environment -> bound:World.t -> mentions:term list -> prove:(environment -> bool) -> term -> string
(** [missing_law env ~bound ~mentions ~prove statement], for a refusal saying
    that a method does not find the law [statement] among the laws visible
    here, where [prove env'] says whether the method's own lookup finds it
    in the environment [env']: ["; T registers a law that gives it, but no
    import makes it visible: import it"] when it does with the laws that a
    theory [T] of the loaded ancestry registers [[algebra]] and no import
    makes visible, besides the visible ones, under the ancestry's
    instances (at most three such theories, nearest first); ["; no theory
    of the loaded ancestry registers a law that gives it"] when none does;
    and [""] when the environment has no hidden theory, or the visible laws
    give it under the ancestry's instances, so that what is missing is not
    a law. A theory is tried only if one of its laws mentions no operation
    that the terms [mentions], the law and the facts it is had from, do
    not. The search charges no work and spends its own allowance of steps,
    not the environment's, so that a refusal made and caught inside another
    method changes no search; its answer is kept in the environment's
    cache. *)

val missing_operation : environment -> scope:(string * simple_type) list -> string -> int -> simple_type -> string
(** [missing_operation env ~scope name arity ty], for a refusal saying that
    {!operation} finds no operation [name] at [ty]: ["; "] and resolution's
    account of the first of its [arity] dictionaries that does not resolve
    there, which names an instance that the ancestry declares but no import
    makes visible; [""] when the constant is not declared or resolution
    gives no account. *)

(** {1 The operations} *)

val operations : string
(** The prefix of the operation classes' constants, [Prelude.Operations.]. *)

val order : string
(** The prefix of the comparisons' constants, [Prelude.Order.]. *)

val operation_names : string list
(** The operations and comparisons whose laws are sought. *)

val constant_exists : signature -> string -> bool
(** Whether the signature declares a constant of the name. *)

val operation :
  signature -> resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  scope:(string * simple_type) list -> string -> int -> simple_type -> term option
(** [operation signature ~resolve ~scope name arity ty] is the class
    operation [name] at the carrier [ty], applied to its first [arity]
    arguments, which are dictionaries resolved among [scope]; [None] when the
    constant is not declared, is not an operation of one carrier, or a
    dictionary does not resolve. *)

val operations_in : term -> string list
(** The operations among {!operation_names} that a term mentions, at
    whatever carrier. Shared nodes are scanned once; traversal charges the
    active kernel work budget. *)

val dictionaries_first : (simple_type -> bool) -> thm -> thm
(** A law with its dictionary variables, those of a type the predicate
    holds of, first among its quantifiers, as {!at_dictionaries} reads it:
    the order in which a statement fixes its variables and its classes is
    not part of what it says. *)

val at_dictionaries :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> thm -> thm option
(** A class-generic law at the types it is instantiated at: its leading
    dictionary variables are instantiated with the dictionaries that resolve
    at their types among [scope], and the routes of coercions grounded as
    the goal's terms take them.  [None] when a dictionary does not resolve,
    so that the law does not hold at those types. *)

val specialise :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> simple_type -> thm -> thm option
(** A class-generic law at a carrier: its leading dictionary variables, each
    of a class at the law's one carrier variable, are instantiated as
    {!at_dictionaries} does once the carrier variable is the carrier.  A law
    with no leading dictionary is returned as it is; [None] when a
    dictionary does not resolve, so that the law does not hold at the
    carrier. *)

val at_instance :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> simple_type -> thm -> thm option
(** An equation, under any quantifiers, at a carrier that is an instance of
    its own: the type of its left side is matched against the carrier,
    whatever type variables it has, so that a law about a type constructor applied to variables, such as one
    about the words of every width, is had at the words of one width.  The
    leading dictionary variables are then instantiated as {!specialise} does,
    with those that resolve among [scope]; [None] when the statement is not an
    equation, does not match the carrier, or a dictionary does not resolve.
    Carrier preflight traverses quantified syntax with cooperative polling;
    it constructs no discarded dictionary-specialisation proofs. Successful
    instance construction and its full judgement/dependencies are unchanged. *)

val registered :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> simple_type -> thm list -> (string list * thm) list
(** The registered laws that hold at a carrier, specialised, each with the
    operations it mentions. *)

val available :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> simple_type -> thm list -> (string list * thm) list
(** The laws that hold at a carrier, each with the operations it mentions:
    those {!registered} specialises to it, and the equations about a type
    constructor applied to variables that {!at_instance} reads at it, as a
    law about the words of every width is had at the words of one width.  A
    law with no dictionary is returned whatever its carrier, as {!registered}
    does; its statement is what tells whether it applies.  A law may
    quantify its dictionaries after its other variables, as one that fixes
    a word before the class of its width does. *)

val about :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> simple_type -> thm -> thm option
(** A law that speaks of a carrier without being an equation at it: the
    statement mentions a type, or a part of one, that is not a bare type
    variable and matches the carrier, so that a law about a map out of the
    words of every width, such as the value of a conjunction of two of them,
    is had at the words of one width.  The type variables are instantiated so,
    and the leading dictionary variables as {!at_instance} does, with those
    that resolve among [scope]; [None] when no type matches or a dictionary
    does not resolve.  The statement is left under its quantifiers, for the
    caller to read. *)

val at_term :
  resolve:(scope:(string * simple_type) list -> simple_type -> term option) ->
  is_class:(simple_type -> bool) -> dictionaries:Dictionary_matching.dictionaries ->
  scope:(string * simple_type) list -> term -> thm -> thm option
(** An equation at the types of a term its left side matches: the type
    variables are those the match gives, however many carriers the law
    spans, so that a law about a map from the words of one width to those of
    another, such as the value of a subrange, is had at the two widths of a
    call.  The leading dictionary variables are then instantiated as
    {!at_instance} does, with those that resolve among [scope]; [None] when
    the statement is not an equation, its left side does not match the term,
    or a dictionary does not resolve.  An equation may hold under premises,
    [P ⇒ l = r], as [0 ≤ x ⇒ |x| = x] does; its left side [l] is matched.
    The statement is left under its quantifiers and premises, for the
    caller to read. *)

val vanishing_shape : term -> bool
(** Whether a statement has, under its quantifiers, the form of a law
    [m • 1 = 0]: an equation whose left side is a natural multiple of one
    and whose right side is zero, at whatever carrier and dictionaries.  It
    is a syntactic filter, made before any law is specialised. *)

val relevant : (string list * thm) list -> term list -> thm list
(** The laws that mention only operations the terms mention: a statement,
    and the facts it is proved with besides, whose rewrites can bring in
    operations of their own. *)

val instance : Dictionary_matching.dictionaries -> term -> thm -> thm option
(** The statement as a direct instance of a law, the two agreeing once
    their dictionaries are reduced to the instances' own operations. *)

val establish :
  environment -> Simp.simpset -> bound:World.t -> (unit -> thm list * thm list) -> term -> thm option
(** [establish env simp ~bound laws statement] proves a statement within the
    grade [bound], unless the environment has established it already, from
    the facts [laws ()] gives, [fixed] and [candidates], which are sought
    only then: as a direct instance of one of them; else by simplifying with
    [fixed], then with [fixed] and each candidate alone, matching the reduced
    statement directly against the candidates as well. Only then are all
    candidates combined: individually valid arithmetic identities need not
    form a terminating rewrite collection. A fact or law above [bound] is not
    used, and of those within it the least graded are tried first, so that a
    classical law the bound admits does not stand in for an intuitionistic
    one. The simpset is cleared of its own rewrites first, keeping the
    environment's dictionaries. A refusal is recalled for the same simpset
    and facts ({!recall}). *)
