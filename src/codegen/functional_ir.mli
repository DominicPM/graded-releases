(** Typed, scoped functional input for backend-owned representations.
    Source correspondence does not certify a native representation or execution. *)
val datatype_of_eliminator :
  (Graded.Ident.t * Graded.Datatype.t) list -> Graded.Kernel.term -> Graded.Datatype.t option
(** Find the datatype whose eliminator has the given constant's symbol,
    independently of its type instantiation. *)

type binding = private {
  id : int;
  name : string;
  variable : Graded.Kernel.term;
  ty : Graded.Kernel.simple_type;
}
type subtype_declaration = private {
  ty : Graded.Kernel.simple_type;
  carrier : Graded.Kernel.simple_type;
  rep : Graded.Kernel.term;
  injective : Graded.Kernel.thm;  (** [⊢ ∀a b. rep a = rep b ⇒ a = b]. *)
  range : Graded.Kernel.thm;  (** [⊢ ∀c. P c = (∃s. rep s = c)]. *)
}
(** A comprehension type at its declared parameters. *)

type subtype = private {
  ty : Graded.Kernel.simple_type;  (** The instance, such as [register]. *)
  carrier : Graded.Kernel.simple_type;  (** Its instantiated host type. *)
  rep : Graded.Kernel.term;  (** The representation map at this instance. *)
  injective : Graded.Kernel.thm;
  range : Graded.Kernel.thm;  (** Both laws at this instance, closed and admitted. *)
  declaration : subtype_declaration;
      (** Instances of one comprehension share this; group them by it. *)
}
(** A comprehension instance: an ordinary nominal type over its carrier. *)

type expression = private {ty : Graded.Kernel.simple_type; node : node}
and node = Local of binding | Global of Graded.Kernel.term
  | Apply of expression * expression | Lambda of binding * expression
  | Match of matching
  | Operation of Functional_operation.t * expression list
      (** A checked operation at its actual supplied operands. Law-bound
          natural operations and selected quotient operations may occur
          partially applied as source callables; backends must separately
          admit any native callable representation. *)
  | Represent of subtype * expression
      (** [rep e]: the carrier value of an element; total. *)
  | Restrict of restriction
      (** An element built from its carrier value, with checked evidence. *)
  | Let of local_definition
      (** [let x = v in b]: [v] is evaluated once, before [b]. *)
  | Observe of observation_call
      (** [o v i₁ … iₖ]: an observation of a codata value; total, and forces at
          most one layer of it. *)
  | Measure of measurement
      (** A selected measure's value at a dictionary: the natural that
          presents the dictionary at run time; total. *)
  | Present of presentation
      (** A dictionary of a measured type built by instances, closed or over
          dictionary variables, computed as the natural that presents it at
          run time; total. *)
  | Construct of codata_field list
      (** A codata value given by one field for each of its observations, in
          declared order, computed when the value is first observed; only the
          whole body of a corecursive construction. *)
  | Erased of Graded.Kernel.term
      (** A source value of a computationally irrelevant type ({!irrelevance}),
          such as a proposition-valued field of a class's operations record.
          It is never evaluated: a target presents a proposition by its unit
          value, and a predicate by the function returning it. *)
and measurement = private {
  measure : Mapping.measure;
  natural : Graded.Kernel.term;  (** The measure's value at this instance. *)
  parameter : Graded.Kernel.term;  (** Its dictionary variable at this instance. *)
  dictionary : expression;  (** The dictionary, presented by its natural. *)
}
and presentation = private {
  presented : Graded.Kernel.term;  (** The dictionary. *)
  conversion : Graded.Kernel.thm;
      (** [value[dictionary := presented] = t], the measure's value at it with
          its instance's operation dispatched. *)
  computed : expression;  (** [t], the natural. *)
}
and codata_field = private {
  selector : Source_codata.observation;  (** The observation, at this instance. *)
  arguments : binding list;  (** Its index variables, bound in [result]. *)
  result : expression;  (** The observation of the constructed value at them. *)
}
and observation_call = private {
  observation : Source_codata.observation;  (** At this instance. *)
  observed : expression;  (** The observed value [v]. *)
  indices : expression list;  (** Exactly the observation's indices. *)
}
and local_definition = private {
  combinator : Graded.Kernel.term;
      (** The source combinator [c] of [c v (λx. b)], at this instance. *)
  binding : binding;  (** [x], bound in [within] only. *)
  bound : expression;  (** [v]. *)
  within : expression;  (** [b]. *)
  pattern : bool;
      (** The source is [c v k], a tuple pattern's [c v (uncurry (λa b. t))],
          and [b] is the case [k x] on the fresh binding [x]. *)
}
and restriction = private {
  subtype : subtype;
  value : expression;  (** The carrier value [c]. *)
  element : Graded.Kernel.term;
      (** The source element [f a₁ … aₙ] the node stands for; reconstruction
          uses it, so the node refines a source term rather than forming one. *)
  characterisation : Graded.Kernel.thm;
      (** [Γ ⊢ rep element = c]. [Γ], the hypotheses of both theorems, is
          always among the guards in scope at the node: the branch equations
          [scrutinee = constructor fields] and the local definitions [x = v]. The lowering rechecks both theorems, so a
          backend may wrap [c] without a check. *)
  membership : Graded.Kernel.thm;  (** [Γ ⊢ P c]. *)
}
and matching = private {
  scrutinee : expression;
  test : bool;
  branches : branch list;
  eliminator : Graded.Kernel.term option;
      (** The datatype's eliminator, at this instance, when the case is a
          source application of it to one handler for each constructor, in
          declared order, the scrutinee and the {!operands}: the case is
          then also that source term. *)
  view : Graded.Kernel.term list option;
      (** When the source case splits a codata value by the constructors of
          its view ({!Graded.Codata_view}), such as a lazy list's [Done] and
          [More]: those constructors, in branch order. The scrutinee is then
          the {!Observe} of the value's view, and each branch matches the
          corresponding constructor of the layer datatype, while the branch
          guard, in the evaluation relation and for restriction evidence, is
          the source's [value = C fields]. *)
  operands : expression list;
      (** The variables a source case's result is applied to, as the case
          [uncurry (λa b c. t) p q] on a pair's first field is applied to
          its second: distinct variables in scope that no handler mentions,
          which each branch body has in place of its handler's binders after
          the constructor's fields. A target need not apply the case to
          them; with an {!eliminator}, the source term is rebuilt with them,
          and they remain variables. *)
}
and branch = private {
  constructor : Graded.Kernel.term;
  fields : binding list;
  body : expression;
  applied : int;
      (** How many of the handler's binders, the fields and then the case's
          {!operands}, the source handler leaves to a case it continues
          with, rather than abstracting them, as a nested tuple pattern
          does: [body] is then the rest of the handler applied to those last
          binders. [λa. uncurry (λb c. t)] leaves its last field, and
          [uncurry (λa b c. t)] both fields of a pair, and every one is
          taken apart in turn, so patterns nest at any field and depth. *)
}
type constructor = private {
  constant : Graded.Kernel.term;
  fields : Graded.Kernel.simple_type list;
}
type declaration = private {
  ty : Graded.Kernel.simple_type;
  constructors : constructor list;
  evidence : Graded.Kernel.thm list;
      (** The injectivity rules and the exhaustion, closed and admitted, with
          the distinctness rules of a datatype that states them. *)
  distinctness : Graded.Constructor_distinctness.t option;
      (** The basis of a distinctness derived from an index, whose premises
          are admitted in place of its rules, which are not derived. *)
}
type datatype = private {
  ty : Graded.Kernel.simple_type;
  constructors : constructor list;
  evidence : Graded.Kernel.thm list;
      (** The declaration's evidence at this instance. *)
  declaration : declaration;
}
type codata_declaration = private {
  ty : Graded.Kernel.simple_type;
  observations : Source_codata.observation list;
  evidence : Graded.Kernel.thm list;
}
(** A codata type at its declared parameters. *)

type codata = private {
  ty : Graded.Kernel.simple_type;
  observations : Source_codata.observation list;  (** In declaration order. *)
  evidence : Graded.Kernel.thm list;
      (** The coinduction principle and the corecursor's computation laws,
          closed and admitted at this instance. *)
  declaration : codata_declaration;
      (** Instances of one codata type share this; group them by it. *)
}
(** A codata instance: a type known only through its observations. *)

type t = private {
  source : Graded.Kernel.term;
  parameters : binding list;
  body : expression;
  globals : Graded.Kernel.term list;
  (** Source globals and the named representative helpers whose execution is
      required by selected quotient operations. The latter need not occur as
      ordinary global expressions in the reconstructed source term. *)
  datatypes : datatype list;
  codata : codata list;
  (** Every codata instance the IR mentions, by instance type. *)
  subtypes : subtype list;
  (** Every comprehension instance the IR mentions, by instance type. *)
  correspondence : Graded.Kernel.thm;
  nodes : int;
  operations : Functional_operation.selection;
}

val lower : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?dispatch:(Graded.Kernel.term -> Graded.Kernel.thm option) -> ?mappings:Mapping.t -> ?operations:Functional_operation.selection ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  ?interpreted:Graded.Kernel.term list ->
  ?natural:(Mapping_natural.view option, Problem.t list) result ->
  Graded.Theory.t -> Functional_lower.t -> (t, Problem.t list) result
(** Reify applications, lambdas and recovered cases without choosing currying,
    ownership, strictness, allocation or target data layout. Binding identifiers
    are unique within the function, including shadowed lambda variables and
    branch fields; names are only presentation hints. Globals retain actual
    declaration/type identities. Datatype instances include instantiated field
    types and checked constructor evidence, including types appearing only in
    local expressions. Each instance also retains its original polymorphic
    declaration, with schematic fields and separately admitted closed evidence.
    Backends can group instances by actual declaration identity without
    reconstructing a schema from printed names or specialized fields.
    [interpreted] supplies the calls at closed dictionary prefixes that the
    plan specialised, the only ones classified as globals; any other such
    call stays an application of its helper. It grants no source or execution
    authority and the enclosing functional program must retain and revalidate
    the associated receipts.
    [natural] is the result of {!Mapping_natural.find} on [mappings] in the
    same theory and world, which a program reifying many functions finds
    once; it is found here when absent.
    Propositions and abstract types without representations fail explicitly.
    An exact, currently validated checked unsigned view can instead remain an
    opaque scalar leaf, including its type arguments. It supplies no datatype
    constructors. This initial boundary supports local identities and ordinary
    first-order helper aliases; composite or callback positions, source matches,
    constructors, literals and mapped/view operations remain explicit refusals.
    This entry point validates the complete mapping collection, including when
    the operation selection is empty, under the same original source choices,
    world and shared control used for subsequent view/type resolution. This
    does not grant operational execution or native admission.

    Selected exact maximal operation calls retain a sealed typed operation node
    and their operands in source order, without discovering their checked
    implementation as an ordinary helper. Natural constructors and law-bound
    natural operations become opaque operation nodes. Without a selected natural
    presentation, the registered Peano datatype is retained for data-only
    representation and matches use its checked constructors. A source match
    under a selected natural presentation is refused with [export.ir.natural.match]
    until that presentation supplies its own checked match lowering. Revalidate
    the full selection before matching; all ordinary
    calls and operand dependencies remain exposed. Reconstruction uses the exact
    original source operation application and preserves its alpha correspondence.

    Reconstruct the logical evaluation relation from this IR and require its
    alpha-equivalence to the supplied, closed source theorem's relation.
    This checks reification of the source receipt, not an operational semantics
    or a recursion termination proof. Foreign, open or excessive-world evidence
    is refused. Every visited node charges the request control's step budget.

    A comprehension type that no other package claims is a subtype: an
    ordinary nominal type whose carrier is inspected in the same position.
    [rep e] becomes {!Represent}. A saturated call whose callee has the
    kernel specification [⊢ ∀x. rep (f x) = e x] becomes {!Restrict}, with
    the carrier value lowered in its place; the callee is not a global.
    Recognition is by kernel identity and theorem shape, never by name.

    A local definition [c v (λx. b)], whose combinator [c] has the checked
    definition [c = λa f. f a] ({!Graded.Local_definition}), becomes {!Let}; the
    combinator is not a global and the abstraction is no callback. A tuple
    pattern [let (a, b) = v in t], the application [c v k] of such a
    combinator to the eliminator [k = uncurry (λa b. t)] of [v]'s datatype
    awaiting its scrutinee, becomes the {!Let} of a fresh value [x] whose
    body is the case [k x] on it, a nested pattern casing on any field in
    turn; the source is rebuilt from [k] and the handlers, without the
    abstractions, and the handlers are no callbacks.

    A fully applied registered datatype eliminator is recognised inside
    application and selected-operation operands, the values of local
    definitions, as in [let y = (if t then f x else g x) in b], and lambda
    bodies too, as in a tuple pattern's handler
    [uncurry (λa b. if t then x else y)]. Its constructor handlers become
    branch bodies with local fields, retaining the actual source eliminator
    rather than misclassifying them as escaping callbacks, so a target
    evaluates only the branch the scrutinee selects.

    A codata type registered by the codata package is presented through its
    observations: their index and result types are inspected inside it. An
    observation applied to exactly its value and indices, recognised by its
    registry identity ({!Source_codata}), becomes {!Observe}; the observation
    is not a global. An observation used as a function value is a global:
    the plan selects it as the function applying it to its value and
    indices. *)

val lower_corecursive : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?dispatch:(Graded.Kernel.term -> Graded.Kernel.thm option) -> ?mappings:Mapping.t -> ?operations:Functional_operation.selection ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  ?interpreted:Graded.Kernel.term list ->
  ?natural:(Mapping_natural.view option, Problem.t list) result ->
  Graded.Theory.t -> Source_corecursion.t -> (t, Problem.t list) result
(** Reify a corecursive construction as {!Construct}: each field body is
    lowered as {!lower} lowers a case-free expression, under the parameters
    and that field's indices, except that an application of a datatype's
    registered eliminator to one abstraction over each constructor's
    fields and a scrutinee, including inside application operands,
    becomes a {!Match} that retains the eliminator. The correspondence is the construction's own
    observation equations, [⊢ ∀x₁ … xₙ. (∀i₁ … iₖ. o₁ (f x₁ … xₙ) i₁ … iₖ = r₁)
    ∧ …], and the statement rebuilt from the IR must be alpha-equivalent to
    it. By the codata package's coinduction these equations determine
    [f x₁ … xₙ]; whether the construction is productive is for the recursion
    account to check. *)

val validate_subtypes : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Recheck every {!Restrict} against the guards in scope at it, and
    every {!Represent} against its comprehension, in the current signature
    and world, as {!lower} checked them. *)

val subtype : t -> Graded.Kernel.simple_type -> subtype option
(** The comprehension instance at an exact type, if the IR has one. *)

val measured : (expression -> Graded.Kernel.term) -> measurement -> Graded.Kernel.term
(** The source term a {!Measure} stands for, given the source term of its
    dictionary. *)

val irrelevance : Graded.Theory.t -> Graded.Kernel.simple_type -> bool
(** [irrelevance theory] decides, with memory, whether values of a type carry
    no computation: propositions, functions into them, and comprehensions of
    the theory over such carriers, such as [set α]. Lowering erases every such
    value ({!Erased}); a definition whose own result is a proposition is still
    refused. *)

val carriers : ?mappings:Mapping.t -> ?theory:Graded.Theory.t -> t list -> Graded.Kernel.simple_type -> Graded.Kernel.simple_type option
(** The carrier of each comprehension instance the IRs list, at its exact
    type, and the naturals of the dictionaries a selected measure presents. A
    backend writes such a type as its carrier: {!Represent} is then its
    element, {!Restrict} its value and {!Measure} its dictionary, all already
    checked, so the presentation adds no conversion. With [theory], any other
    comprehension type that no selected representation claims, such as a
    schematic field of a generic datatype, has its carrier too. *)

val present_carriers : (Graded.Kernel.simple_type -> Graded.Kernel.simple_type option) ->
  Graded.Kernel.simple_type -> Graded.Kernel.simple_type
(** A type with every comprehension instance, at any depth, replaced by its
    carrier as {!carriers} finds it. *)

val evaluation_relation : ?control:Graded.Search_control.t -> t -> Graded.Kernel.term
(** Reconstruct the source-language logical relation, including existential
    constructor alternatives, using only ordinary kernel term constructors. *)

val children : expression -> expression list
(** The immediate subexpressions of a node, in evaluation order: a match's
    scrutinee before its branch bodies. *)

val global : expression -> Graded.Kernel.term option
(** The constant a global reference names. *)

val local : expression -> binding option
(** The binding a local reference names. *)

val applications : expression -> expression * expression list
(** The head of an application spine and its arguments, in order: an
    expression that is no application is its own head, with none. *)

val lambdas : ?limit:int -> expression -> binding list * expression
(** The bindings of an expression's leading abstractions, outermost first,
    at most [limit] of them when it is given, and the body within them. *)

val opened : int -> expression -> (binding list * expression) option
(** The bindings of exactly the given number of leading abstractions and
    the body within them, when the expression has that many. *)

type helper_index
(** Invocation-owned nominal index of selected helper headers. No body or
    proof is traversed, and no source selection is admitted by this index. *)

val empty_helper_index : helper_index
val index_helpers : control:Graded.Search_control.t -> t list -> helper_index
(** Index an export inventory once, charging the caller for every header.
    Duplicate identities are recorded and refuse only when actually consulted.
    Unrelated definitions neither consume the callback-selection allowance nor
    enter expansion. No mutable control or global cache is retained. *)

val expand_callbacks : control:Graded.Search_control.t -> callee:Graded.Kernel.term ->
  helpers:helper_index -> t -> (expression * t list, Problem.t list) result
(** Expose saturated, nonrecursive selected helpers that consume function
    values containing calls of [callee]: lambdas, and selected helpers
    applied to fewer values than they take, as a tuple pattern's
    [uncurry (λa b. t)] is. Return the expanded expression and exactly
    the helper implementations used. This is an untrusted analysis proposal,
    not a new IR correspondence or an execution receipt: its consumer must
    prove the complete source correspondence from those current selections.
    Computed ordinary operands remain ordered, once-only beta bindings;
    function values are substituted hygienically and execute only where the
    selected helper applies them. Recursive helper cycles are refused.
    The caller, used helper bodies and generated expressions share limits of
    100000 nodes and depth 128; unused helper bodies are not traversed. At
    most 1024 distinct helper headers may be consulted by actual expansion
    and its recursive-cycle checks. Functions without a recursive callback do
    not consult the index. Every traversal
    charges [control]. *)

val pure_term : ?control:Graded.Search_control.t -> expression ->
  (Graded.Kernel.term, Problem.t list) result
(** Reconstruct a case-free source expression. A recovered case needs a source
    case combinator or its evaluation relation; it is never replaced by an
    arbitrary uninterpreted constant. *)

val case_in_context : control:Graded.Search_control.t -> expression -> matching option
(** Expose a case inside an application or selected operation, placing its
    surrounding expression in each branch. Never crosses a lambda, local
    definition or codata boundary. The result has no source eliminator: it
    is a branch-specific execution account, which recursion reconstruction
    must still prove equivalent to the original source body. *)
