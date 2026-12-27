(** The trusted kernel: implementation.  The interface {!Kernel} (in
    [kernel.mli]) makes [thm] abstract and [simple_type] and [term] private, so
    theorems can be built only by the rules and declaration principles
    defined here. *)

[@@@warning "+4"]

module Names = Map.Make (String)

type certificate = Certificate.t

(** The kinds of declaration, as the indices of {!symbol}: distinct
    variant types, so that matching on a declaration of one kind meets no
    constructor of another.  No value of them is ever built. *)
type type_constructor = [ `Type_constructor ]

type constant = [ `Constant ]

type axiom = [ `Axiom ]

(** A variable: a name and a type, with their hash, computed when it is made
    so that it is never recomputed.  A binder is a [var], so an abstraction
    cannot bind anything else. *)
type var = { var_name : string; var_ty : simple_type; var_hash : int }

and 'kind symbol = {
  name : string;
  stamp : int;
  declaration : 'kind declaration;
  certificate : certificate;
}

(** A declaration, of the kind its index names.  A constant records its
    generic type and its support. *)
and _ declaration =
  | Type_declaration : int * World.t -> type_constructor declaration
  | Constant_declaration : simple_type * World.t -> constant declaration
  | Axiom_declaration : term -> axiom declaration

and simple_type =
  | Type_variable of string
  | Type_application of type_constructor symbol * simple_type list * type_summary

(** A compound type records a structural hash, its certificate and its
    support from its parts. Its identity is used only in physical tables,
    as for compound terms. *)
and type_summary = { type_hash : int; type_dependencies : certificate; type_grade : World.t;
                     type_identity : int }

(** A compound term records a structural hash, its certificate, its support
    and its type, all computed from its parts when it is built, so none is
    ever recomputed by walking the term.  [variable_filter] is a bloom filter
    of the term's free variables: every variable free in the term sets its
    bit in the filter ({!variable_bit}), so a variable whose bit is clear is
    not free in the term.  A set bit proves nothing, so the filter only ever
    rules a variable out.  The filter usually holds the bits of the free
    variables alone, so that a closed term has the empty filter even where
    it binds variables: an abstraction clears its binder's bit when
    {!binder_bit_shared} finds no other free variable that sets it.  Every
    free variable has its bit in the filter by induction on the building of
    terms by {!comb} and {!abs}, the only constructors of compound terms:
    the filter of an application is the union of its parts', and that of
    an abstraction its body's, less the binder's bit only where no free
    variable of the abstraction sets that bit.  [identity] tells the node apart from the nodes built
    near it, for the tables that compare nodes physically ({!Term_nodes}):
    structurally equal copies built apart have different identities, so
    they do not all fall into one bucket.  It is not structure: it never
    enters a structural hash, an equality, an order, an image or a
    fingerprint, and two copies differ in it alone. *)
and summary = { hash : int; dependencies : certificate; support : World.t; ty : simple_type; variable_filter : int;
                identity : int }

and term =
  | Variable of var
  | Constant of constant symbol * simple_type
  | Application of term * term * summary
  | Abstraction of var * term * summary

(** {2 Comparison}

    Kernel values are compared by these functions only.  A symbol is its
    stamp; the order puts names first so that it is independent of the
    order in which declarations were allocated. *)

let symbol_equal a b = a == b || a.stamp = b.stamp

let symbol_compare a b =
  if a == b then 0
  else match String.compare a.name b.name with 0 -> Int.compare a.stamp b.stamp | c -> c

let rec type_equal a b =
  a == b ||
  match a, b with
  | Type_variable x, Type_variable y -> String.equal x y
  | Type_application (s, xs, m), Type_application (t, ys, n) ->
      m.type_hash = n.type_hash && symbol_equal s t && List.equal type_equal xs ys
  | (Type_variable _ | Type_application _), _ -> false

let rec type_compare a b =
  if a == b then 0
  else
    match a, b with
    | Type_variable x, Type_variable y -> String.compare x y
    | Type_variable _, Type_application _ -> -1
    | Type_application _, Type_variable _ -> 1
    | Type_application (s, xs, _), Type_application (t, ys, _) ->
        match symbol_compare s t with 0 -> List.compare type_compare xs ys | c -> c

(** Whether two variables are the same: the same name and type. *)
let var_equal v w =
  v == w || (v.var_hash = w.var_hash && String.equal v.var_name w.var_name && type_equal v.var_ty w.var_ty)

(** A total order on variables: by name, then by type. *)
let var_compare v w =
  if v == w then 0
  else match String.compare v.var_name w.var_name with 0 -> type_compare v.var_ty w.var_ty | c -> c

let rec term_equal a b =
  a == b ||
  match a, b with
  | Variable v, Variable w -> var_equal v w
  | Constant (c, s), Constant (d, t) -> symbol_equal c d && type_equal s t
  | Application (f, x, m), Application (g, y, n) -> m.hash = n.hash && term_equal f g && term_equal x y
  | Abstraction (v, x, m), Abstraction (w, y, n) -> m.hash = n.hash && var_equal v w && term_equal x y
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false

let rec term_compare a b =
  if a == b then 0
  else
    let tag = function Variable _ -> 0 | Constant _ -> 1 | Application _ -> 2 | Abstraction _ -> 3 in
    match a, b with
    | Variable v, Variable w -> var_compare v w
    | Constant (c, s), Constant (d, t) -> (match symbol_compare c d with 0 -> type_compare s t | c -> c)
    | Application (f, x, _), Application (g, y, _) ->
        (match term_compare f g with 0 -> term_compare x y | c -> c)
    | Abstraction (v, x, _), Abstraction (w, y, _) -> (match var_compare v w with 0 -> term_compare x y | c -> c)
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> Int.compare (tag a) (tag b)

(** {2 Refusal} *)

type origin = Kernel_condition | Grade_exceeded | Not_applicable | Fault

exception Refused of {origin : origin; reason : string}

(** [refuse rule condition] refuses an operation of the rule or operation
    [rule] whose [condition] did not hold. *)
let refuse rule condition = raise (Refused {origin = Kernel_condition; reason = rule ^ ": " ^ condition})

(** {2 Declaration identities and certificates} *)

(* Every domain that declares reads and increments the counter. *)
let next_stamp = Atomic.make_contended 0

(** Stamps are issued from 1 upwards.  An allocation past [max_int] wraps
    the counter to negative values, which are refused like [max_int]
    itself; issuing a stamp twice would take a further 2{^62} allocations. *)
let fresh_stamp rule =
  let previous = Atomic.fetch_and_add next_stamp 1 in
  if previous < 0 || previous = max_int then
    refuse rule "the space of declaration identities is exhausted";
  previous + 1

(** The union of two certificates, failing in the name of [rule] where they
    disagree on a declaration.

    A certificate that contains the other is already their union, and the
    two cannot disagree, since every entry of the other is one of its own:
    it is returned, the first where each contains the other, as
    {!Certificate.union} returns it.  Inclusion is decided without building
    or merging nodes, which the union would do where the two differ, so the
    common case of a term or theorem whose parts declare nothing new costs
    no allocation.

    Every application and abstraction joins the certificates of its parts,
    and the same few pairs recur, so the latest unions of a fixed number of
    pairs are remembered ({!Certificate.Memo}): 2048 sets of four, chosen by
    a hash of both digests, each set's most recently used first.  A
    remembered result is used only for the physically same ordered pair of
    certificates; certificates are immutable, so the union of that pair is
    the result recorded for it, in whichever set and way it is kept, and the
    placement decides only which pairs are still remembered.  A conflict is
    never remembered: it is detected again and raised under the current
    rule.  The memo belongs to one domain and is never shared. *)
let union_sets = 2048

(** What the kernel keeps for each domain: the memo of certificate unions
    above, the counter of {!next_identity} and the cache of {!constant_at}.
    They share one record so that a constructor, which wants an identity and
    usually a union, reads domain-local state once. *)
type domain_state = {
  unions : Certificate.Memo.memo;
  mutable identity : int;
  constants : (constant symbol * simple_type * term) option array;
}

let domain_state = Domain.DLS.new_key (fun () ->
    { unions = Certificate.Memo.create ~sets:union_sets;
      identity = (Domain.self () :> int) lsl 40;
      constants = Array.make 1024 None })

(* The union of two distinct certificates, through [local]'s memo. *)
let union_within local rule a b =
  try Certificate.Memo.union local.unions a b
  with Certificate.Conflict key -> refuse rule ("conflicting declarations of " ^ Certificate.describe key)

let union_certificate rule a b = if a == b then a else union_within (Domain.DLS.get domain_state) rule a b

let union_in local rule a b = if a == b then a else union_within local rule a b

let fresh_symbol rule key declaration dependencies =
  let stamp = fresh_stamp rule in
  let name = match key with Certificate.Type_name n | Constant_name n | Axiom_name n -> n in
  { name; stamp; declaration;
    certificate = union_certificate rule dependencies (Certificate.singleton key stamp) }

let fun_symbol =
  fresh_symbol "initial" (Type_name "fun") (Type_declaration (2, World.intuitionistic)) Certificate.empty

let prop_symbol =
  fresh_symbol "initial" (Type_name "prop") (Type_declaration (0, World.intuitionistic)) Certificate.empty

(** {2 Hashing and certificates of syntax}

    Hashes serve the tables below, which compare keys physically, so a
    collision costs time and never correctness.  A symbol contributes only
    its stamp.  A compound type or term carries its hash, computed from its
    parts, so a hash reflects all of its structure at constant cost.

    [mix] folds a part into the hash so far by a multiply, then
    scrambles the result by a 64-bit finaliser (xor-shift, multiply,
    xor-shift), so that the hash of a compound depends non-linearly on
    the hash of each of its parts.  A linear step, [acc * K + value],
    would add an argument's hash into its application's: a list such as
    a string literal, an application nested in its last argument, would
    hash as the sum of its elements' hashes, so that literals permuting
    their characters collided, as did characters whose codes have as
    many of each bit.  It allocates nothing and keeps hashes
    non-negative, as table indices need. *)
let mix acc value =
  let h = acc * 0x100000001b3 + value in
  let h = (h lxor (h lsr 31)) * 0x3f58476d1ce4e5b9 in
  let h = (h lxor (h lsr 29)) * 0x14d049bb133111eb in
  (h lxor (h lsr 32)) land max_int

(** {2 Grades} *)

(** The support of a declared type constructor. *)
let declared_type_support symbol =
  match symbol.declaration with Type_declaration (_, support) -> support

(** {2 Summaries of types} *)

let type_hash = function
  | Type_variable name -> mix 1 (Hashtbl.hash name)
  | Type_application (_, _, summary) -> summary.type_hash

let type_certificate = function
  | Type_variable _ -> Certificate.empty
  | Type_application (_, _, summary) -> summary.type_dependencies

(** The support of a type: the join of the supports of its constructors. *)
let type_support = function
  | Type_variable _ -> World.intuitionistic
  | Type_application (_, _, summary) -> summary.type_grade

(** A compound node's identity: the next number of the building domain's
    counter, so that taking one needs no synchronisation. Each domain starts
    at its own offset. The memo tables still compare nodes physically, so a
    collision affects lookup cost alone. *)
let next_identity local =
  local.identity <- local.identity + 1;
  local.identity

(** The only constructor of compound types.  It records the summary of the
    result from those of its arguments, failing in the name of [rule] if
    they combine conflicting declarations.  It checks no arity: every
    caller passes as many arguments as the constructor takes. *)
let type_application_in local rule symbol args =
  let hash, dependencies, grade = List.fold_left (fun (hash, dependencies, grade) arg ->
      mix hash (type_hash arg), union_in local rule dependencies (type_certificate arg),
      World.join grade (type_support arg))
      (mix 2 symbol.stamp, symbol.certificate, declared_type_support symbol) args in
  Type_application (symbol, args, { type_hash = hash; type_dependencies = dependencies; type_grade = grade;
                                    type_identity = next_identity local })

let type_application rule symbol args = type_application_in (Domain.DLS.get domain_state) rule symbol args

let prop_type = type_application "initial" prop_symbol []

let alpha_type = Type_variable "α"

let beta_type = Type_variable "β"

let fun_ty a b = type_application "fun_ty" fun_symbol [a; b]

let eq_symbol = fresh_symbol "initial" (Constant_name "=")
    (Constant_declaration (fun_ty alpha_type (fun_ty alpha_type prop_type), World.intuitionistic))
    (union_certificate "initial" fun_symbol.certificate prop_symbol.certificate)

let term_hash = function
  | Variable v -> v.var_hash
  | Constant (symbol, ty) -> mix (mix 4 symbol.stamp) (type_hash ty)
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.hash

(** The single bit of {!summary.variable_filter} a variable sets: one of 62
    positions chosen from its hash, which is never negative.  Equal variables
    hash alike, so they set the same bit. *)
let variable_bit v = 1 lsl (v.var_hash mod 62)

(** A filter of the free variables of [tm]; see {!summary.variable_filter}. *)
let variable_filter = function
  | Variable v -> variable_bit v
  | Constant _ -> 0
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.variable_filter

(** The most nodes {!binder_bit_shared} visits: enough to reach the
    occurrences of a binder in the closures a computation builds, few
    enough that building an abstraction costs a constant. *)
let binder_walk_bound = 64

exception Walk_exhausted

(** Whether a free variable of [λv. b] may set the bit of [v]: [false] only
    where none does.  The walk enters only the nodes whose filter holds the
    bit, since a filter without it proves that no free variable sets it,
    and passes over [v] and the binders it meets under it; it answers
    [true] once it has visited {!binder_walk_bound} nodes. *)
let binder_bit_shared v b =
  let bit = variable_bit v in
  let budget = ref binder_walk_bound in
  let rec shared bound tm =
    variable_filter tm land bit <> 0 &&
    match tm with
    | Variable u -> not (List.exists (var_equal u) bound)
    | Constant _ -> false
    | Application (f, x, _) -> visit (); shared bound f || shared bound x
    | Abstraction (w, c, _) -> visit (); shared (w :: bound) c
  and visit () = decr budget; if !budget < 0 then raise Walk_exhausted in
  try shared [ v ] b with Walk_exhausted -> true

(** The variable of the given name and type, with its hash computed once. *)
let make_var name ty = { var_name = name; var_ty = ty; var_hash = mix (mix 3 (Hashtbl.hash name)) (type_hash ty) }

(** A variable as a term. *)
let var_term v = Variable v

(** {2 Sets of variables}

    Contexts and free-variable sets are hash-consed sets of variables
    ({!Hashed_set}), so that adding, removing and finding a variable leave
    the rest of a set shared, and a union or inclusion of two contexts
    that are equal, or nearly so, costs the parts in which they differ:
    a derivation passing many binders or quantifiers in turn does not
    walk its whole context at each step.

    Invariant: {!var_compare} is a total order on variables, [0] exactly when
    they have the same name and equal types, which is when {!var_equal}
    holds of them; such variables have equal hashes.  A set therefore holds
    each variable once, finds a variable exactly when an equal one is in it,
    and lists its elements in {!var_compare} order without duplicates, as
    contexts and free-variable sets have always been listed.  No answer
    depends on sharing or on the hash: see {!Hashed_set}. *)
module Variables = Hashed_set.Make (struct
  type t = var
  let compare = var_compare
  let hash v = v.var_hash
  let check _ _ = ()
end)

(** The union of two sets of variables, one of them itself where it
    contains the other. *)
let variable_union = Variables.union

(** A set without the given variables. *)
let variables_without set variables = List.fold_left (fun set v -> Variables.remove v set) set variables

(** The variables of a set that satisfy a predicate. *)
let variables_filter keep set = Variables.fold (fun v kept -> if keep v then kept else Variables.remove v kept) set set

(** A theorem: its context, as a set of variables, its hypotheses, sorted
    by {!alpha_compare}, its conclusion, its grade and its certificate.
    [listed] memoises the context as the list {!context} returns, so that
    repeated requests return one list; a race between domains computes it
    twice at worst, equal each time. *)
type thm = Sequent of {
    context : Variables.t;
    hypotheses : term list;
    conclusion : term;
    grade : World.t;
    certificate : certificate;
    mutable listed : term list option;
  }

(** A type variable, as the key of a type substitution; {!to_type_variable}
    alone makes one. *)
type type_variable = simple_type

(** Invariant: the certificate of every symbol in an index is contained in
    [certificate].  Each extension joins the new symbol's certificate into
    the signature's, {!initial}'s certificate is that of [=], which contains
    those of [fun] and [prop], and a merge joins both certificates.
    [declarations] counts the certificate's entries: an extension adds the
    one entry its fresh symbol's certificate has beyond the dependencies the
    signature already holds, and a merge the entries it copies.  It decides
    nothing but which side of a merge is copied into the other. *)
type signature = {
  type_index : type_constructor symbol Names.t;
  const_index : constant symbol Names.t;
  axioms : (axiom symbol * thm) Names.t;
  definitions : thm Names.t;
  type_definitions : (string * thm * thm) Names.t;
  certificate : certificate;
  declarations : int;
}

(** The generic type and support of a declared constant. *)
let const_info symbol = match symbol.declaration with Constant_declaration (ty, support) -> ty, support

(** Per-traversal tables preserve sharing without retaining syntax afterwards.
    A compound node is hashed by its identity, not its structure: a table
    holding many structurally equal copies, as a term built afresh at each
    occurrence has, would otherwise hold them all in one bucket and take
    time quadratic in their number.  A leaf, which has no identity, is
    hashed by its structure. *)
let node_hash = function
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.identity
  | (Variable _ | Constant _) as leaf -> term_hash leaf

module Term_nodes = Hashtbl.Make (struct
  type t = term
  let equal = ( == )
  let hash = node_hash
end)

module Type_nodes = Hashtbl.Make (struct
  type t = simple_type
  let equal = ( == )
  let hash = function
    | Type_application (_, _, summary) -> summary.type_identity
    | Type_variable _ as ty -> type_hash ty
end)

(** {2 Summaries of terms} *)

let term_certificate_in local rule = function
  | Variable v -> type_certificate v.var_ty
  | Constant (symbol, ty) -> union_in local rule symbol.certificate (type_certificate ty)
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.dependencies

let term_certificate rule = function
  | Variable v -> type_certificate v.var_ty
  | Constant (symbol, ty) -> union_certificate rule symbol.certificate (type_certificate ty)
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.dependencies

(** The support of a term: the join of the supports of the constants and
    type constructors occurring in it, including those in its types.  A
    compound term records it. *)
let term_grade = function
  | Variable v -> type_support v.var_ty
  | Constant (symbol, ty) -> World.join (snd (const_info symbol)) (type_support ty)
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.support

let type_of = function
  | Variable { var_ty = ty; _ } | Constant (_, ty) -> ty
  | Application (_, _, summary) | Abstraction (_, _, summary) -> summary.ty

(** The only constructors of compound terms.  Each checks that its parts
    use compatible declarations and records the summary of the result.
    Neither checks types: every caller passes parts of matching types,
    either checked, as {!make_application} does, or built so by construction.
    The filter of an application is the union of its parts', and that of
    an abstraction its body's, less the binder's bit where
    {!binder_bit_shared} finds that no free variable of the abstraction
    sets it.  Where the parts' filters hold the bits of their free
    variables alone, so does the result's, unless the walk gave up. *)
let comb rule f x =
  let ty = match type_of f with
    | Type_application (s, [ _; cod ], _) when s == fun_symbol -> cod
    | Type_variable _ | Type_application _ -> refuse rule "the function does not have a function type" in
  let local = Domain.DLS.get domain_state in
  let dependencies = union_in local rule (term_certificate_in local rule f) (term_certificate_in local rule x) in
  let variable_filter = variable_filter f lor variable_filter x in
  Application (f, x, { hash = mix (mix 5 (term_hash f)) (term_hash x); dependencies;
                support = World.join (term_grade f) (term_grade x); ty;
                variable_filter; identity = next_identity local })

let abs rule v b =
  let local = Domain.DLS.get domain_state in
  let dependencies = union_in local rule (type_certificate v.var_ty) (term_certificate_in local rule b) in
  let ty = type_application_in local rule fun_symbol [v.var_ty; type_of b] in
  let filter = variable_filter b and bit = variable_bit v in
  let variable_filter = if filter land bit = 0 || binder_bit_shared v b then filter else filter land lnot bit in
  Abstraction (v, b, { hash = mix (mix 6 v.var_hash) (term_hash b); dependencies;
               support = World.join (type_support v.var_ty) (term_grade b); ty;
               variable_filter; identity = next_identity local })

let admits_certificate signature certificate = Certificate.subset certificate signature.certificate

let require_certificate rule what signature certificate =
  if not (admits_certificate signature certificate) then
    refuse rule (what ^ " uses declarations outside this signature")

(** A theorem, certified by its premises, its conclusion, the context
    entries in [introduced] and the further certificate [dependencies].

    Invariant: a theorem's certificate contains the certificates of its
    context entries, its hypotheses and its conclusion.  Each rule preserves
    it by certifying only the syntax that is new: a rule handed a context passes it as [introduced];
    every other context entry and hypothesis of a result is an entry or
    hypothesis of a premise, or an instance of one by {!instantiate_type_variables} or
    {!instantiate_variables}, whose certificate lies within the premise's and the
    replacements', which those rules pass as [dependencies].  The
    conclusion is certified here; for a compound term that costs constant
    time.  The foundational schemas, which name identities of their own,
    pass them as [dependencies]. *)
let sequent rule ?(premises = []) ?(dependencies = Certificate.empty) ?(introduced = [])
    ~context ~hypotheses ~grade conclusion =
  let local = Domain.DLS.get domain_state in
  let certificate = List.fold_left (fun acc (Sequent { certificate; _ }) ->
      union_in local rule acc certificate) dependencies premises in
  (* The entries of a context are mostly of a few types, whose certificates
     are shared.  A union is idempotent and only grows its first argument,
     so a part physically equal to the accumulated certificate, or to the
     part last joined into it, adds nothing and is skipped: no declaration
     goes uncertified and no conflict goes unreported, since joining a
     certificate already contained raises none. *)
  let rec join acc last = function
    | [] -> acc
    | tm :: rest ->
        let part = term_certificate_in local rule tm in
        if part == last || part == acc then join acc last rest else join (union_in local rule acc part) part rest in
  let certificate = join certificate Certificate.empty (conclusion :: introduced) in
  Sequent { context; hypotheses; conclusion; grade; certificate; listed = None }

(** {2 Types} *)

let type_arity_of symbol = match symbol.declaration with Type_declaration (arity, _) -> arity

let fold_types visit signature accumulator =
  Names.fold (fun name symbol accumulator -> visit name (type_arity_of symbol) accumulator) signature.type_index accumulator

let exists_type predicate signature =
  Names.exists (fun name symbol -> predicate name (type_arity_of symbol)) signature.type_index

let types signature = List.rev (fold_types (fun name arity found -> (name, arity) :: found) signature [])

let get_type_decl rule signature name =
  match Names.find_opt name signature.type_index with
  | Some symbol -> symbol
  | None -> refuse rule ("type " ^ name ^ " is not declared")

let get_type_info rule signature name =
  match (get_type_decl rule signature name).declaration with
  | Type_declaration (arity, support) -> arity, support

let type_arity signature name = fst (get_type_info "type_arity" signature name)

let type_constructor_support signature name = snd (get_type_info "type_constructor_support" signature name)

let type_symbol signature name = get_type_decl "type_symbol" signature name

let type_symbol_opt signature name = Names.find_opt name signature.type_index

let type_arity_opt signature name = Option.map (fun _ -> type_arity signature name) (type_symbol_opt signature name)

let add_type rule signature name arity support dependencies =
  if String.equal name "" then refuse rule "the type name is empty";
  if Names.mem name signature.type_index then
    refuse rule ("type " ^ name ^ " is already declared");
  require_certificate rule "the type" signature dependencies;
  let symbol = fresh_symbol rule (Type_name name) (Type_declaration (arity, support)) dependencies in
  { signature with type_index = Names.add name symbol signature.type_index;
    certificate = union_certificate rule signature.certificate symbol.certificate;
    declarations = signature.declarations + 1 }

let apply_type symbol args =
  match symbol.declaration with
  | Type_declaration (arity, _) when arity = List.length args -> type_application "apply_type" symbol args
  | Type_declaration _ -> refuse "apply_type" ("type " ^ symbol.name ^ " takes a different number of arguments")

(** The signature's own symbol for the constructor [name], checking that it
    takes [count] arguments.  By the invariant of signatures, its
    certificate is contained in the signature's. *)
let applied_type_decl rule signature name count =
  let symbol = get_type_decl rule signature name in
  match symbol.declaration with
  | Type_declaration (arity, _) when arity = count -> symbol
  | Type_declaration (arity, _) -> refuse rule ("type " ^ name ^ " takes " ^ string_of_int arity ^ " arguments")

(* The constructor is the signature's own, so only the arguments, which may
   come from anywhere, have their certificates checked. *)
let make_type signature (name, args) =
  let symbol = applied_type_decl "make_type" signature name (List.length args) in
  List.iter (fun arg -> require_certificate "make_type" "the type" signature (type_certificate arg)) args;
  type_application "make_type" symbol args

type type_syntax = Named_variable of string | Named_application of string * type_syntax list

(* No certificate is checked: every constructor applied is the signature's
   own, whose certificate the signature's contains, and a type variable has
   none, so their union, the type's certificate, is contained too. *)
let make_named_type signature syntax =
  let rec build = function
    | Named_variable name -> Type_variable name
    | Named_application (name, args) ->
        let symbol = applied_type_decl "make_named_type" signature name (List.length args) in
        type_application "make_named_type" symbol (List.map build args) in
  build syntax

let make_type_variable v = Type_variable v

let is_type_variable = function Type_variable _ -> true | Type_application _ -> false

let to_type_variable : simple_type -> type_variable = function
  | Type_variable _ as ty -> ty
  | Type_application _ -> refuse "to_type_variable" "the type is not a type variable"

module Name_set = Set.Make (String)

(** A node awaiting a visit when collecting type variables. *)
type occurrence = Type of simple_type | Term of term

(** The type variables of the types and terms in [pending], each listed
    once, ordered by its last occurrence when they are read from left to
    right.  The traversal visits each physically shared node once,
    rightmost first, and prepends each variable when it first meets it; a
    later meeting is further left, so the first meeting is the last
    occurrence.  Pending work is kept in an explicit list. *)
let occurring_type_variables pending =
  let types = Type_nodes.create 16 and terms = Term_nodes.create 16 in
  let rec visit seen acc = function
    | [] -> acc
    | Type ty :: rest when Type_nodes.mem types ty -> visit seen acc rest
    | Type ty :: rest -> (
        Work_budget.step ();
        Type_nodes.add types ty ();
        match ty with
        | Type_variable name when Name_set.mem name seen -> visit seen acc rest
        | Type_variable name -> visit (Name_set.add name seen) (ty :: acc) rest
        | Type_application (_, args, _) -> visit seen acc (List.fold_left (fun rest arg -> Type arg :: rest) rest args))
    | Term tm :: rest when Term_nodes.mem terms tm -> visit seen acc rest
    | Term tm :: rest -> (
        Work_budget.step ();
        Term_nodes.add terms tm ();
        match tm with
        | Variable { var_ty = ty; _ } | Constant (_, ty) -> visit seen acc (Type ty :: rest)
        | Application (f, x, _) -> visit seen acc (Term x :: Term f :: rest)
        | Abstraction (v, body, _) -> visit seen acc (Term body :: Type v.var_ty :: rest))
  in
  visit Name_set.empty [] pending

let type_variables ty = occurring_type_variables [ Type ty ]

(** The inner substitution returns its argument itself wherever nothing is
    replaced, so unchanged types stay shared.  [memo] records the result for
    each physical node already substituted.  A rebuilt type fails in the
    name of [rule] if it combines conflicting declarations. *)
let rec subst_type_memo rule memo i ty =
  match Type_nodes.find_opt memo ty with
  | Some result -> result
  | None ->
      Work_budget.step ();
      let result =
        match ty with
        | Type_variable _ -> Util.replacement_for ~equal:type_equal ty i ty
        | Type_application (tycon, args, _) ->
            let args' = List.map (subst_type_memo rule memo i) args in
            if List.for_all2 ( == ) args args' then ty else type_application rule tycon args'
      in
      Type_nodes.add memo ty result;
      result

let subst_type_raw rule i ty = match i with [] -> ty | _ -> subst_type_memo rule (Type_nodes.create 8) i ty

let substitute_types theta ty = subst_type_raw "substitute_types" theta ty

(* The domain's [constants] cache holds instances of the logic's constants
   at [α], from {!constant_at}.  A slot holds one instance; a miss or a hash
   collision rebuilds it.  The instance is determined by the declaration and
   type, so neither a hit nor a miss charges proof work.  An entry reaches
   no signature or theorem. *)

(** The constant [symbol] at the instance of its generic type taking the type
    variable [α] to [ty]. *)
let constant_at (symbol : constant symbol) ty =
  let cache = (Domain.DLS.get domain_state).constants in
  let slot = mix symbol.stamp (type_hash ty) land (Array.length cache - 1) in
  match cache.(slot) with
  | Some (cached, key, constant) when cached == symbol && type_equal key ty -> constant
  | _ ->
      let generic, _ = const_info symbol in
      let instance = Work_budget.uncharged (fun () ->
          subst_type_raw "constant_at" [ (ty, alpha_type) ] generic) in
      let constant = Constant (symbol, instance) in
      ignore (term_certificate "constant_at" constant);
      cache.(slot) <- Some (symbol, ty, constant);
      constant

(** {2 Constants and terms} *)

let get_const_decl rule signature name =
  match Names.find_opt name signature.const_index with
  | Some symbol -> symbol
  | None -> refuse rule ("constant " ^ name ^ " is not declared")

let fold_constants visit signature accumulator =
  Names.fold (fun name symbol accumulator -> visit name (fst (const_info symbol)) accumulator) signature.const_index accumulator

let exists_constant predicate signature =
  Names.exists (fun name symbol -> predicate name (fst (const_info symbol))) signature.const_index

let constants signature = List.rev (fold_constants (fun name ty found -> (name, ty) :: found) signature [])

let constant_type signature name = fst (const_info (get_const_decl "constant_type" signature name))

let constant_support signature name = snd (const_info (get_const_decl "constant_support" signature name))

let constant_symbol signature name = get_const_decl "constant_symbol" signature name

let constant_symbol_opt signature name = Names.find_opt name signature.const_index

let constant_type_opt signature name = Option.map (fun symbol -> fst (const_info symbol)) (constant_symbol_opt signature name)

let add_const rule signature name ty support dependencies =
  if String.equal name "" then refuse rule "the constant name is empty";
  if Names.mem name signature.const_index then
    refuse rule ("constant " ^ name ^ " is already declared");
  let dependencies = union_certificate rule dependencies (type_certificate ty) in
  require_certificate rule "the constant" signature dependencies;
  let symbol = fresh_symbol rule (Constant_name name)
      (Constant_declaration (ty, support)) dependencies in
  { signature with const_index = Names.add name symbol signature.const_index;
    certificate = union_certificate rule signature.certificate symbol.certificate;
    declarations = signature.declarations + 1 }

(** A total order on terms identifying exactly the alpha-equivalent ones. *)
let rec variable_order_under env x1 x2 =
  Work_budget.step ();
  match env with
  | [] -> var_compare x1 x2
  | (t1, t2) :: oenv ->
      if var_equal x1 t1 then if var_equal x2 t2 then 0 else -1
      else if var_equal x2 t2 then 1
      else variable_order_under oenv x1 x2

(** Whether two physically equal subterms are unaffected by the binder
    correspondence that reaches them.  [renamed] holds the bits of the
    variables of each pair of [env] whose binders differ.  A variable that
    is in no such pair is matched by a pair of equal binders, or by none, so
    it corresponds to itself, and a variable bound within the term is
    matched by the pair of equal binders its own binder adds on both sides;
    a term none of whose free variables can be in such a pair therefore
    compares equal to itself under [env] whichever pair each of its
    variables finds. *)
let unaffected_by_renaming renamed tm = variable_filter tm land renamed = 0

(** The bits to add to [renamed] on passing binders [x1] and [x2]. *)
let renamed_bits x1 x2 = if var_equal x1 x2 then 0 else variable_bit x1 lor variable_bit x2

(** Order two terms modulo the binder correspondence [env]. *)
let rec order_under renamed env tm1 tm2 =
  Work_budget.step ();
  if tm1 == tm2 && unaffected_by_renaming renamed tm1 then 0
  else
    match (tm1, tm2) with
    | Variable x1, Variable x2 -> variable_order_under env x1 x2
    | Constant _, Constant _ -> term_compare tm1 tm2
    | Application (s1, t1, _), Application (s2, t2, _) ->
        let c = order_under renamed env s1 s2 in
        if c <> 0 then c else order_under renamed env t1 t2
    | Abstraction (x1, t1, _), Abstraction (x2, t2, _) ->
        let c = type_compare x1.var_ty x2.var_ty in
        if c <> 0 then c else order_under (renamed lor renamed_bits x1 x2) ((x1, x2) :: env) t1 t2
    | Constant _, _ -> -1
    | _, Constant _ -> 1
    | Variable _, _ -> -1
    | _, Variable _ -> 1
    | Application _, _ -> -1
    | _, Application _ -> 1

(** Whether two terms are equal modulo the binder correspondence [env]: the
    case [= 0] of {!order_under} with the same shortcuts, without choosing
    which side is the lesser. *)
let rec equal_under renamed env tm1 tm2 =
  Work_budget.step ();
  (tm1 == tm2 && unaffected_by_renaming renamed tm1)
  ||
  match tm1, tm2 with
  | Variable x1, Variable x2 -> variable_order_under env x1 x2 = 0
  | Constant _, Constant _ -> term_equal tm1 tm2
  | Application (s1, t1, _), Application (s2, t2, _) ->
      equal_under renamed env s1 s2 && equal_under renamed env t1 t2
  | Abstraction (x1, t1, _), Abstraction (x2, t2, _) ->
      type_equal x1.var_ty x2.var_ty && equal_under (renamed lor renamed_bits x1 x2) ((x1, x2) :: env) t1 t2
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false

(** Pairs of application nodes, by physical identity, in an open-addressed
    table of the two nodes of each pair side by side.  A pair is hashed by
    the identities of its nodes, not their structures: the pairs a
    comparison of two copies finds equal are pairs of structurally equal
    nodes, and many of them, such as the copies of a numeral's tail, have
    one structure, which would put them all at one place and make each
    lookup a scan of them.  The slots are compared physically, so a
    collision of identities costs time alone.  The table records which
    slots it has filled, so that emptying it costs the pairs it holds. *)
module Node_pairs = struct
  type t = {
    mutable slots : term array;
    mutable count : int;
    mutable filled : int array;  (** the left slot of each pair, in its first [count] entries *)
    mutable lent : bool;
  }

  (** The filler of an empty slot: a node of its own, which no pair holds. *)
  let vacant = Variable (make_var "" prop_type)

  let initial = 64

  let create () = { slots = Array.make (2 * initial) vacant; count = 0; filled = Array.make initial 0; lent = false }

  (* The slot of the pair's left node, an even index below [length]; the
     right node is in the next. *)
  let start length a b = (mix (node_hash a) (node_hash b) land (length / 2 - 1)) * 2

  let mem table a b =
    let slots = table.slots in
    let mask = Array.length slots - 1 in
    let rec look i =
      let left = slots.(i) in
      left != vacant && ((left == a && slots.(i + 1) == b) || look ((i + 2) land mask)) in
    look (start (Array.length slots) a b)

  let rec place slots a b i =
    if slots.(i) == vacant then (slots.(i) <- a; slots.(i + 1) <- b; i)
    else place slots a b ((i + 2) land (Array.length slots - 1))

  (** Remember a pair not yet in the table, which is kept at most half full. *)
  let add table a b =
    if 4 * (table.count + 1) > Array.length table.slots then begin
      let old = table.slots in
      let slots = Array.make (2 * Array.length old) vacant and filled = Array.make (Array.length old) 0 in
      for k = 0 to table.count - 1 do
        let left = old.(table.filled.(k)) and right = old.(table.filled.(k) + 1) in
        filled.(k) <- place slots left right (start (Array.length slots) left right)
      done;
      table.slots <- slots;
      table.filled <- filled
    end;
    table.filled.(table.count) <- place table.slots a b (start (Array.length table.slots) a b);
    table.count <- table.count + 1

  (* Each domain lends its table to one comparison at a time, so that a
     comparison neither allocates a table nor makes the collector mark one;
     a comparison that finds it lent makes its own. *)
  let lendable = Domain.DLS.new_key create

  let borrow () =
    let table = Domain.DLS.get lendable in
    if table.lent then create () else (table.lent <- true; table)

  (* The most pairs a returned table keeps room for: a quarter of a
     million, four mebibytes of slots, so that the comparisons of copies a
     computation makes, of thousands of nodes each, reuse its room. *)
  let largest = 1 lsl 18

  (* Emptying the table costs the pairs it holds, which the comparison has
     already paid for, and keeps none of its nodes alive.  One that a
     larger comparison grew is replaced, so that it holds no more than
     room for [largest] pairs once returned. *)
  let return table =
    if table == Domain.DLS.get lendable then
      if Array.length table.slots > 2 * largest then Domain.DLS.set lendable (create ())
      else begin
        for k = 0 to table.count - 1 do
          let i = table.filled.(k) in
          table.slots.(i) <- vacant;
          table.slots.(i + 1) <- vacant
        done;
        table.count <- 0;
        table.lent <- false
      end
end

(** The application nodes {!alpha_equal} compares before it remembers the
    pairs it has found equal. *)
let remembered_after = 64

(** What one comparison keeps: how many pairs of application nodes it has
    compared, and the pairs it has found equal, borrowed once more than
    {!remembered_after} have been compared, so that a comparison of copies
    built apart is linear in their nodes, not in the paths through them. *)
type comparison = { mutable compared : int; mutable found : Node_pairs.t option }

let remembered comparison =
  comparison.compared <- comparison.compared + 1;
  if comparison.compared <= remembered_after then None
  else match comparison.found with
    | Some found -> Some found
    | None -> let found = Node_pairs.borrow () in comparison.found <- Some found; Some found

(* Run a comparison from its root, returning the table it borrowed however
   it ends. *)
let from_root walk tm1 tm2 =
  let comparison = { compared = 0; found = None } in
  match walk comparison tm1 tm2 with
  | result -> Option.iter Node_pairs.return comparison.found; result
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      Option.iter Node_pairs.return comparison.found;
      Printexc.raise_with_backtrace error backtrace

(* {!alpha_compare} below the root, with what the comparison keeps. *)
let rec order_outside_binders comparison tm1 tm2 =
  match tm1, tm2 with
  | Application (s1, t1, _), Application (s2, t2, _) when tm1 != tm2 ->
      Work_budget.step ();
      let ordered () =
        match order_outside_binders comparison s1 s2 with 0 -> order_outside_binders comparison t1 t2 | c -> c in
      (match remembered comparison with
       | None -> ordered ()
       | Some found ->
           if Node_pairs.mem found tm1 tm2 then 0
           else match ordered () with
             | 0 -> Node_pairs.add found tm1 tm2; 0
             | c -> c)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> order_under 0 [] tm1 tm2

(** A total order on terms identifying exactly the alpha-equivalent ones:
    {!order_under} outside every binder, where the order of two nodes found
    equal depends on them alone, remembering such pairs as {!alpha_equal}
    does, so that ordering hypotheses built apart, as a theorem's
    hypotheses are joined and sorted, costs work linear in their nodes. *)
let alpha_compare tm1 tm2 =
  match tm1, tm2 with
  | Application _, Application _ when tm1 != tm2 ->
      from_root order_outside_binders tm1 tm2
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> order_under 0 [] tm1 tm2

(* {!alpha_equal} below the root, with what the comparison keeps. *)
let rec equal_outside_binders comparison tm1 tm2 =
  match tm1, tm2 with
  | Application (s1, t1, _), Application (s2, t2, _) when tm1 != tm2 ->
      Work_budget.step ();
      (match remembered comparison with
       | None -> equal_outside_binders comparison s1 s2 && equal_outside_binders comparison t1 t2
       | Some found ->
           Node_pairs.mem found tm1 tm2
           || (equal_outside_binders comparison s1 s2 && equal_outside_binders comparison t1 t2
               && (Node_pairs.add found tm1 tm2; true)))
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> equal_under 0 [] tm1 tm2

(** Alpha-equivalence, exactly the terms {!alpha_compare} orders as [0].
    Two copies of a term built apart, such as the sides that a congruence
    rebuilds over a computed value, share no nodes with each other, though
    each shares its own subterms: a subterm reached along several paths is
    one node.  Outside every binder, where equality depends on the two nodes
    alone, a pair of application nodes found equal is remembered once more
    than {!remembered_after} have been compared, so that each pair is
    compared once and the comparison is linear in the nodes of the copies,
    not in the paths through them.  A comparison that meets no two distinct
    applications at its root keeps nothing. *)
let alpha_equal tm1 tm2 =
  match tm1, tm2 with
  | Application _, Application _ when tm1 != tm2 ->
      from_root equal_outside_binders tm1 tm2
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> equal_under 0 [] tm1 tm2

(** A list with the tail [t'] in place of its own tail [t], returning the
    list [l] itself where the tail is physically unchanged. *)
let with_tail l h t t' = if t' == t then l else h :: t'

(** Union of hypothesis lists sorted by {!alpha_compare}.  Of an
    alpha-equivalent pair the one from [l1] is kept.  Where the union is a
    list already, that list is returned itself, so a sequent's hypotheses
    stay physically shared with its premises': [l1] (or [l2]) whole where
    the other adds nothing, and otherwise whichever tail is unaltered.  A
    tail of [l2] may stand for a tail of the union only where the head kept
    from [l1] is the head of [l2] itself, so the choice of [h1] is
    respected. *)
let rec term_union l1 l2 =
  Work_budget.step ();
  match (l1, l2) with
  | _ when l1 == l2 -> l1
  | [], l2 -> l2
  | l1, [] -> l1
  | h1 :: t1, h2 :: t2 ->
      let c = alpha_compare h1 h2 in
      if c = 0 then
        let t' = term_union t1 t2 in
        if t' == t1 then l1 else if h1 == h2 && t' == t2 then l2 else h1 :: t'
      else if c < 0 then with_tail l1 h1 t1 (term_union t1 l2)
      else with_tail l2 h2 t2 (term_union l1 t2)

(** Remove the alpha-equivalents of a term from a sorted list, returning the
    list itself where nothing is removed. *)
let rec term_remove t l =
  Work_budget.step ();
  match l with
  | s :: ss ->
      let c = alpha_compare t s in
      if c > 0 then with_tail l s ss (term_remove t ss) else if c = 0 then ss else l
  | [] -> l

(** A list of hypotheses in the order and without the duplicates a theorem
    keeps them: sorted by {!alpha_compare}, keeping the earliest of
    alpha-equivalent terms, as the sort is stable. *)
let sort_hypotheses hypotheses =
  let rec deduplicate = function
    | first :: second :: rest when alpha_equal first second -> deduplicate (first :: rest)
    | first :: rest -> first :: deduplicate rest
    | [] -> []
  in
  deduplicate (List.stable_sort alpha_compare hypotheses)

(** Map a function over a theorem's hypotheses, keeping them as a theorem
    keeps them.  Where every image is its original the list is sorted and
    without alpha-equivalent duplicates already, by the invariant of
    theorems, and is returned itself. *)
let map_hypotheses f hypotheses =
  let images = List.map f hypotheses in
  if List.for_all2 ( == ) hypotheses images then hypotheses else sort_hypotheses images

let is_variable = function Variable _ -> true | Constant _ | Application _ | Abstraction _ -> false

let make_variable (name, ty) = Variable (make_var name ty)

let to_variable = function
  | Variable v -> v
  | Constant _ | Application _ | Abstraction _ -> refuse "to_variable" "the term is not a variable"

(* A constant's certificate is its symbol's joined with its type's.  The
   symbol is the signature's own, whose certificate the signature contains
   by its invariant, so only the type, which may come from anywhere, has its
   certificate checked. *)
let make_constant signature (name, theta) =
  let symbol = get_const_decl "make_constant" signature name in
  let ty = subst_type_raw "make_constant" theta (fst (const_info symbol)) in
  require_certificate "make_constant" "the constant's type" signature (type_certificate ty);
  Constant (symbol, ty)

(* Whether [ty] is an instance of [generic], extending the bindings of the
   type variables of [generic] in [bindings]. *)
let rec instance_bindings generic ty bindings =
  match bindings with
  | None -> None
  | Some known ->
      match generic, ty with
      | Type_variable name, _ -> (
          match List.assoc_opt name known with
          | Some bound -> if type_equal bound ty then bindings else None
          | None -> Some ((name, ty) :: known))
      | Type_application (c, args, _), Type_application (d, args', _)
        when symbol_equal c d && List.compare_lengths args args' = 0 ->
          List.fold_left2 (fun bindings arg arg' -> instance_bindings arg arg' bindings) bindings args args'
      | Type_application _, _ -> None

(* The constant at [ty], which must be an instance of the declared type.  It
   is then the constant {!make_constant} builds at the substitution that
   matching finds, without instantiating the declared type again, and as
   there only the type's certificate is checked. *)
let make_constant_at_type signature (name, ty) =
  let symbol = get_const_decl "make_constant_at_type" signature name in
  match instance_bindings (fst (const_info symbol)) ty (Some []) with
  | None -> refuse "make_constant_at_type" ("constant " ^ name ^ " has no instance of the requested type")
  | Some _ ->
      require_certificate "make_constant_at_type" "the constant's type" signature (type_certificate ty);
      Constant (symbol, ty)

let make_abstraction (bvar, bod) =
  match bvar with
  | Variable v -> abs "make_abstraction" v bod
  | Constant _ | Application _ | Abstraction _ -> refuse "make_abstraction" "the binder is not a variable"

let make_application (f, a) =
  match type_of f with
  | Type_application (s, [ ty; _ ], _) when s == fun_symbol ->
      if type_equal ty (type_of a) then comb "make_application" f a
      else refuse "make_application" "the argument's type is not the function's domain"
  | Type_variable _ | Type_application _ -> refuse "make_application" "the function does not have a function type"

(** A bounded cache of the free-variable sets of compound terms, one entry
    in each slot, the term's hash choosing the slot. The entry names its
    term, which is compared physically, so a collision never answers for
    another term, and an evicted set is recomputed from the term. The cache
    holds its terms strongly: at most its size of them, per domain, until
    they are evicted or {!forget_caches} empties it, which a domain does
    when it goes idle. *)
module Free_sets = struct
  (** A term's set, and the list {!free_set} returns for it once asked, so
      that repeated requests return one list. *)
  type entry = { key : term; set : Variables.t; mutable listed : term list option }

  type t = entry array

  (* The entry of no term: its key is made here and never handed out. *)
  let vacant = { key = Variable { var_name = ""; var_ty = Type_variable ""; var_hash = 0 };
                 set = Variables.empty; listed = None }

  let create size : t = Array.make size vacant

  let index cache key = term_hash key mod Array.length cache

  (** The entry in [key]'s slot, which is [key]'s only if its [key] is. *)
  let slot cache key = cache.(index cache key)

  let find cache key = let entry = slot cache key in if entry.key == key then Some entry else None

  let add cache entry = cache.(index cache entry.key) <- entry

  let clear cache = Array.fill cache 0 (Array.length cache) vacant
end

(** A domain's cache of free-variable sets, and the table of one traversal
    computing sets, which the domain lends to one {!free_entry} at a time
    and takes back emptied: a table made for each cache miss was most of
    what a miss allocated. *)
type free_state = { cache : Free_sets.t; values : Variables.t Term_nodes.t; mutable values_lent : bool }

let free_state = Domain.DLS.new_key (fun () ->
    { cache = Free_sets.create 4096; values = Term_nodes.create 16; values_lent = false })

(** The calling domain's memos of certificate unions, of constant instances
    and of free-variable sets, dropped: each entry is recomputed alike when
    next asked for, so this changes no result, but an idle domain holds no
    term, nor certificate of a signature, that nothing else uses any more. *)
let forget_caches () =
  let local = Domain.DLS.get domain_state in
  Certificate.Memo.clear local.unions;
  Array.fill local.constants 0 (Array.length local.constants) None;
  Free_sets.clear (Domain.DLS.get free_state).cache

(** The work left after one subterm's free-variable set is known: what
    follows from that set, innermost first.  Each frame holds the sets it
    already has, so no step looks up a set that an earlier step computed. *)
type free_set_pending =
  | Finished
  | Function_of of term * term * free_set_pending
      (** The set is the function's, of this application and argument. *)
  | Argument_of of term * Variables.t * free_set_pending
      (** The set is the argument's, of this application with this function set. *)
  | Body_of of term * var * free_set_pending
      (** The set is the body's, of this abstraction and binder. *)

(** The free-variable set of the compound term [root], which is in neither
    [values] nor the cache.  The set of each node is computed once from
    those of its parts, after them, and recorded in [values], the table of
    one traversal, and in the cache; pending work is kept in an explicit
    continuation, so depth uses no stack.  A node whose {!variable_filter}
    is empty has no free variable and is not entered: a closed term, such
    as the data of a computation, has the empty set however large it is and
    whatever the cache has evicted.  A node found in the cache is recorded
    in [values] too, so that within one traversal no node's set is computed
    twice, whatever the cache evicts.

    It charges no work, hit or miss: what the cache holds depends on what
    was asked before and on what a collection has dropped, and the budget
    decides whether a proof succeeds, so what a query is charged cannot
    depend on whether the cache answers it. The traversals that ask for
    sets charge for the nodes they visit. *)
let compute_free_set cache values root =
  let known tm =
    match Term_nodes.find_opt values tm with
    | Some _ as found -> found
    | None ->
        let entry = Free_sets.slot cache tm in
        if entry.Free_sets.key == tm then Some entry.set else None in
  let finish tm set = Term_nodes.replace values tm set; Free_sets.add cache { Free_sets.key = tm; set; listed = None }; set in
  let rec descend tm pending =
    match tm with
    | Variable v -> complete (Variables.singleton v) pending
    | Constant _ -> complete Variables.empty pending
    | (Application _ | Abstraction _) when variable_filter tm = 0 -> complete Variables.empty pending
    | Application (f, x, _) -> (
        match known tm with
        | Some set -> Term_nodes.replace values tm set; complete set pending
        | None -> descend f (Function_of (tm, x, pending)))
    | Abstraction (v, body, _) -> (
        match known tm with
        | Some set -> Term_nodes.replace values tm set; complete set pending
        | None -> descend body (Body_of (tm, v, pending)))
  and complete set = function
    | Finished -> set
    | Function_of (tm, x, pending) -> descend x (Argument_of (tm, set, pending))
    | Argument_of (tm, function_set, pending) ->
        complete (finish tm (variable_union function_set set)) pending
    | Body_of (tm, v, pending) ->
        complete (finish tm (Variables.remove v set)) pending
  in
  descend root Finished

(** The cache entry of the compound term [root], computed if it is not
    cached.  The set of each compound node is computed once from those of
    its parts and kept in the cache, so the conversions that ask for the
    sets of a term's subterms and then of the term itself do the work of
    one traversal. *)
let free_entry root =
  let state = Domain.DLS.get free_state in
  let cache = state.cache in
  match Free_sets.find cache root with
  | Some entry -> entry
  | None ->
      let set =
        if state.values_lent then compute_free_set cache (Term_nodes.create 16) root
        else begin
          (* A table only grows while lent, so one taken back with few
             entries has few buckets and is cheap to empty; a larger one is
             replaced, so that no later small miss pays for its buckets. *)
          let return () =
            if Term_nodes.length state.values > 64 then Term_nodes.reset state.values
            else Term_nodes.clear state.values;
            state.values_lent <- false in
          state.values_lent <- true;
          match compute_free_set cache state.values root with
          | set -> return (); set
          | exception error -> return (); raise error
        end in
      (* The parts' entries computed after the root's may have evicted it. *)
      match Free_sets.find cache root with
      | Some entry -> entry
      | None -> let entry = { Free_sets.key = root; set; listed = None } in Free_sets.add cache entry; entry

(** The free variables of a term as a set. *)
let free_variable_set root =
  match root with
  | Variable v -> Variables.singleton v
  | Constant _ -> Variables.empty
  | Application _ | Abstraction _ when variable_filter root = 0 -> Variables.empty
  | Application _ | Abstraction _ -> (free_entry root).set

(** The free variables of a term as a list sorted by {!term_compare}; for
    a compound term, the list its cache entry records, made once. *)
let free_set root =
  match root with
  | Variable _ -> [ root ]
  | Constant _ -> []
  | Application _ | Abstraction _ when variable_filter root = 0 -> []
  | Application _ | Abstraction _ ->
      let entry = free_entry root in
      match entry.listed with
      | Some listed -> listed
      | None -> let listed = List.map var_term (Variables.elements entry.set) in entry.listed <- Some listed; listed

(** {!free_variable_set} within a traversal that records the sets it meets
    in [values], so that it computes the set of each node at most once. *)
let free_set_within values root =
  match root with
  | Variable v -> Variables.singleton v
  | Constant _ -> Variables.empty
  | Application _ | Abstraction _ when variable_filter root = 0 -> Variables.empty
  | Application _ | Abstraction _ ->
      match Term_nodes.find values root with
      | set -> set
      | exception Not_found ->
          let cache = (Domain.DLS.get free_state).cache in
          match Free_sets.find cache root with
          | Some entry -> Term_nodes.replace values root entry.set; entry.set
          | None -> compute_free_set cache values root

(** The node tables of one {!ordered_free_variables} traversal: the free
    variable set and the order of each node it has met. *)
type ordering = {
  sets : Variables.t Term_nodes.t;
  orders : var list Term_nodes.t;
  mutable lent : bool;
}

let ordering_tables () = { sets = Term_nodes.create 16; orders = Term_nodes.create 16; lent = true }

(* Each domain lends one pair of tables to a traversal at a time and takes
   them back emptied: tables made for each traversal were a measurable share
   of all allocation. A traversal begun while the pair is lent, as one a work
   poll starts may be, makes its own. *)
let lent_ordering = Domain.DLS.new_key (fun () -> { (ordering_tables ()) with lent = false })

let borrow_ordering () =
  let tables = Domain.DLS.get lent_ordering in
  if tables.lent then ordering_tables () else (tables.lent <- true; tables)

(* Emptying a table costs its buckets, which stay as many as the largest
   traversal needed; one that a very large traversal grew is replaced, so
   that no later small traversal pays for clearing them. *)
let return_ordering tables =
  let empty table = if Term_nodes.length table > 4096 then Term_nodes.reset table else Term_nodes.clear table in
  if tables == Domain.DLS.get lent_ordering then (empty tables.sets; empty tables.orders; tables.lent <- false)

(* Whether a term is a variable, a constant or closed: one that needs no
   node table to order. *)
let unordered = function
  | Variable _ | Constant _ -> true
  | (Application _ | Abstraction _) as tm -> variable_filter tm = 0

let ordering_free tables tm =
  match tm with
  | Variable v -> Variables.singleton v
  | Constant _ -> Variables.empty
  | Application _ | Abstraction _ -> free_set_within tables.sets tm

let ordering_order tables tm =
  match tm with
  | Variable v -> [ v ]
  | Constant _ -> []
  | Application _ | Abstraction _ ->
      if Variables.is_empty (ordering_free tables tm) then [] else Term_nodes.find tables.orders tm

(* The variables of [later] not in [set], appended to [earlier]. *)
let ordering_append earlier set later =
  if List.for_all (fun v -> Variables.mem v set) later then earlier
  else earlier @ List.filter (fun v -> not (Variables.mem v set)) later

let ordering_pending tables tm rest =
  match tm with
  | Variable _ | Constant _ -> rest
  | Application _ | Abstraction _
    when Variables.is_empty (ordering_free tables tm) || Term_nodes.mem tables.orders tm -> rest
  | Application _ | Abstraction _ -> (tm, false) :: rest

let rec ordering_visit tables = function
  | [] -> ()
  | (tm, _) :: rest when Term_nodes.mem tables.orders tm -> ordering_visit tables rest
  | (tm, ready) :: rest -> (
      Work_budget.step ();
      match tm with
      | Application (f, x, _) ->
          let free_x = ordering_free tables x in
          let covered = Variables.subset (ordering_free tables f) free_x in
          if ready then (
            let order_x = ordering_order tables x in
            Term_nodes.add tables.orders tm
              (if covered then order_x else ordering_append order_x free_x (ordering_order tables f));
            ordering_visit tables rest)
          else
            ordering_visit tables (ordering_pending tables x
              (if covered then (tm, true) :: rest else ordering_pending tables f ((tm, true) :: rest)))
      | Abstraction (v, body, _) ->
          if ready then (
            Term_nodes.add tables.orders tm (List.filter (fun w -> not (var_equal v w)) (ordering_order tables body));
            ordering_visit tables rest)
          else ordering_visit tables (ordering_pending tables body ((tm, true) :: rest))
      | Variable _ | Constant _ -> ordering_visit tables rest)

(* [terms] read from the right, every one ordered already. *)
let ordering_result tables rightmost =
  let rec gather covered acc = function
    | [] -> List.rev_map var_term acc
    | tm :: rest ->
        let set = ordering_free tables tm in
        if Variables.subset set covered then gather covered acc rest
        else gather (variable_union covered set) (ordering_append acc covered (ordering_order tables tm)) rest in
  gather Variables.empty [] rightmost

(** The free variables of [terms], each once, ordered by their last
    occurrences from left to right.

    Read from the right, the free variables of an application are those of
    its argument, in their order, followed by those of its function that
    are not free in the argument; those of an abstraction are those of its
    body without the binder.  This order is computed for each node after
    its parts, from the cached free-variable sets, and recorded, so each
    physically distinct node is visited at most once.  A node with no free
    variables, and a function whose free variables are all free in its
    argument, contribute nothing and are not entered.  Pending work is kept
    in an explicit list.

    Terms that are all variables, constants or closed are ordered directly,
    and the others with tables borrowed ({!borrow_ordering}) for the
    traversal. *)
let ordered_free_variables terms =
  if List.for_all unordered terms then
    (* Read from the right, each variable is put before those found
       already, the first time it is met. *)
    let met v = List.exists (function
        | Variable w -> var_equal v w
        | Constant _ | Application _ | Abstraction _ -> false) in
    List.fold_left (fun found tm -> match tm with
        | Variable v when not (met v found) -> tm :: found
        | Variable _ | Constant _ | Application _ | Abstraction _ -> found) [] (List.rev terms)
  else
    let tables = borrow_ordering () in
    match
      let rightmost = List.rev terms in
      ordering_visit tables (List.fold_right (ordering_pending tables) rightmost []);
      ordering_result tables rightmost
    with
    | result -> return_ordering tables; result
    | exception error ->
        let backtrace = Printexc.get_raw_backtrace () in
        return_ordering tables;
        Printexc.raise_with_backtrace error backtrace

let free_variables tm = ordered_free_variables [ tm ]

let free_variables_of_list terms = ordered_free_variables terms

(** The list is sorted only where it is not already, as a context is. *)
let free_variables_within variables tm =
  let free = free_set tm in
  Util.subset ~compare:term_compare free variables
  || (not (Util.strictly_sorted ~compare:term_compare variables)
      && Util.subset ~compare:term_compare free (List.sort_uniq term_compare variables))

(** Whether the variable [v] is free in [tm].  A variable whose bit is clear
    in the filter of [tm] is ruled out at once; otherwise the answer comes
    from the term's free-variable set, computed at most once for each
    physically distinct node and cached for later queries.  Any term but a
    variable [v] is free in [tm] exactly where it occurs as a leaf, which is
    decided by a walk visiting each physically shared node once. *)
let is_free_in v tm =
  match v with
  | Variable w -> variable_filter tm land variable_bit w <> 0 && Variables.mem w (free_variable_set tm)
  | Constant _ | Application _ | Abstraction _ ->
      let visited = Term_nodes.create 16 in
      let rec visit = function
        | [] -> false
        | tm :: rest ->
            Work_budget.step ();
            match tm with
            | Variable _ | Constant _ -> term_equal tm v || visit rest
            | Application _ | Abstraction _ when Term_nodes.mem visited tm -> visit rest
            | Application (f, x, _) -> Term_nodes.add visited tm (); visit (f :: x :: rest)
            | Abstraction (_, body, _) -> Term_nodes.add visited tm (); visit (body :: rest)
      in
      visit [ tm ]

let term_type_variables tm = occurring_type_variables [ Term tm ]

module Summary = struct
  let filter = variable_filter

  let admits tm = function
    | Variable v -> variable_filter tm land variable_bit v <> 0
    | Constant _ | Application _ | Abstraction _ -> invalid_arg "Kernel.Summary.admits: not a variable"

  let closed tm = variable_filter tm = 0
end

(** The first variant of the variable [v] by priming that is not in the
    set [avoid]. *)
let rec variant_outside avoid v =
  Work_budget.step ();
  if not (Variables.mem v avoid) then v
  else variant_outside avoid (make_var (v.var_name ^ "'") v.var_ty)

(** The free variables of [avoid] are collected once, from their cached
    sets, rather than searched again for every primed candidate. *)
let variant avoid v =
  match v with
  | Variable w ->
      Variable (variant_outside (List.fold_left (fun acc tm -> variable_union acc (free_variable_set tm)) Variables.empty avoid) w)
  | Constant _ | Application _ | Abstraction _ -> refuse "variant" "the term is not a variable"

(** The state of one traversal that replaces variables by images of type
    [Image.t]: terms for a substitution, variables for the renamings of an
    instantiation.

    Results of compound terms are keyed by the physical node and by the
    physical identity of the traversal's binder-dependent argument, on which
    the result depends.  Substitutions are compared by their contents to
    keep one physical representative of each, so that {!memoised} finds a
    result again wherever the same substitution recurs.  No answer depends on
    the sharing: a miss recomputes the same result. *)
module Traversal (Image : sig
    type t
    val equal : t -> t -> bool
    val hash : t -> int
  end) = struct
  module Substitutions = Hashtbl.Make (struct
    type t = (Image.t * var) list
    let equal = List.equal (fun (t, x) (u, y) -> Image.equal t u && var_equal x y)
    let hash = List.fold_left (fun acc (t, x) -> mix (mix acc (Image.hash t)) x.var_hash) 7
  end)

  (** A substitution's replacements by variable, for a substitution given
      physically, as the traversal passes its representatives along. *)
  module By_variable = Hashtbl.Make (struct
    type t = var
    let equal = var_equal
    let hash v = v.var_hash
  end)

  module Lookups = Hashtbl.Make (struct
    type t = (Image.t * var) list
    let equal = ( == )
    let hash = function [] -> 0 | (_, x) :: _ -> x.var_hash
  end)

  (** The tables of free-variable sets and of long substitutions are made
      when first wanted: a traversal that meets no abstraction, or only
      short substitutions, never wants them. *)
  type t = {
    results : ((Image.t * var) list * term) list Term_nodes.t;
    sets : Variables.t Term_nodes.t Lazy.t;
    representatives : (Image.t * var) list Substitutions.t;
    lookups : Image.t By_variable.t Lookups.t Lazy.t;
  }

  let create () =
    { results = Term_nodes.create 16; sets = lazy (Term_nodes.create 16); representatives = Substitutions.create 8;
      lookups = lazy (Lookups.create 8) }

  (** Substitutions this long or shorter are searched; a longer one is
      looked up in a table made once for it. *)
  let searched = 8

  (** The replacement of [v] in [substitution], the first pair for it as
      {!Util.replacement_for} finds it, at a cost independent of the
      substitution's length beyond {!searched}. *)
  let find traversal substitution v =
    if List.compare_length_with substitution searched <= 0 then
      Option.map fst (List.find_opt (fun (_, x) -> var_equal x v) substitution)
    else
      let lookups = Lazy.force traversal.lookups in
      let table = match Lookups.find_opt lookups substitution with
        | Some table -> table
        | None ->
            let table = By_variable.create 16 in
            List.iter (fun (image, x) -> if not (By_variable.mem table x) then By_variable.add table x image) substitution;
            Lookups.add lookups substitution table;
            table in
      By_variable.find_opt table v

  (** The free variables of [tm], from this traversal's table of sets. *)
  let free_set traversal tm = free_set_within (Lazy.force traversal.sets) tm

  let memoised traversal key tm compute =
    let cached = Option.value ~default:[] (Term_nodes.find_opt traversal.results tm) in
    match List.assq_opt key cached with
    | Some result -> result
    | None ->
        let result = compute () in
        Term_nodes.replace traversal.results tm ((key, result) :: cached);
        result

  let representative traversal substitution =
    match Substitutions.find_opt traversal.representatives substitution with
    | Some found -> found
    | None -> Substitutions.add traversal.representatives substitution substitution; substitution

  (** The pairs of a representative substitution whose variable is free in
      [tm]: the substitution itself where that is all of them, and otherwise
      the representative of the remaining pairs. *)
  let restrict traversal substitution tm =
    let free = free_set traversal tm in
    let relevant (_, x) = Variables.mem x free in
    if List.for_all relevant substitution then substitution
    else representative traversal (List.filter relevant substitution)
end

(** Traversals replacing variables by terms. *)
module Term_traversal = Traversal (struct
  type t = term
  let equal = term_equal
  let hash = term_hash
end)

(** Traversals renaming bound variables to variables. *)
module Renaming_traversal = Traversal (struct
  type t = var
  let equal = var_equal
  let hash v = v.var_hash
end)

(** The union of the bits of the variables of a substitution. *)
let substitution_filter ilist = List.fold_left (fun acc (_, x) -> acc lor variable_bit x) 0 ilist

(** The inner substitution returns its argument itself, not a copy, wherever
    no variable is replaced, so an unchanged body is recognised by physical
    equality in constant time and untouched subterms stay shared.  Every
    node it builds is certified by {!comb} and {!abs}.

    At an abstraction the substitution is restricted to the variables free
    in it, and an abstraction in which none is free is returned itself.
    The binder is renamed exactly when a remaining replacement has it free,
    which the cached free-variable sets decide; its new name is the first
    variant by priming that is free neither in the body after substitution
    nor in a replacement.  The body is then substituted once, with the
    renaming added to the substitution.

    [filter] holds the bits of the variables of [ilist].  A term whose
    {!variable_filter} shares no bit with it has none of them free, so
    substituting in it replaces nothing and would return it itself: it is
    returned without being entered. *)
let substitution =
  let open Term_traversal in
  let rec substitute traversal filter ilist tm =
    Work_budget.step ();
    if variable_filter tm land filter = 0 then tm else
    match tm with
    | Variable v -> Option.value ~default:tm (find traversal ilist v)
    | Constant _ -> tm
    | Application (s, t, _) -> memoised traversal ilist tm (fun () ->
        let s' = substitute traversal filter ilist s and t' = substitute traversal filter ilist t in
        if s' == s && t' == t then tm else comb "substitute" s' t')
    | Abstraction (v, s, _) -> memoised traversal ilist tm (fun () ->
        match restrict traversal ilist tm with
        | [] -> tm
        | ilist' ->
            let free = free_set traversal in
            let filter' = if ilist' == ilist then filter else substitution_filter ilist' in
            if List.exists (fun (t, _) -> Variables.mem v (free t)) ilist' then
              let replaced w = List.exists (fun (_, x) -> var_equal x w) ilist' in
              let avoid = List.fold_left (fun acc (t, _) -> variable_union acc (free t))
                  (variables_filter (fun w -> not (replaced w)) (free s)) ilist' in
              let v' = variant_outside avoid v in
              abs "substitute" v' (substitute traversal (filter' lor variable_bit v)
                                     (representative traversal ((Variable v', v) :: ilist')) s)
            else
              let s' = substitute traversal filter' ilist' s in
              if s' == s then tm else abs "substitute" v s')
  in
  (* The substitution [theta] as a function on terms, checking its types
     once.  The terms it is applied to share one traversal, so a subterm
     shared between them is visited once for each substitution reached
     under; the result of a node depends on the node and the substitution
     alone, so sharing the traversal does not change any result. *)
  fun (theta : (term * var) list) ->
    List.iter (fun (t, x) ->
        if not (type_equal (type_of t) x.var_ty) then
          refuse "substitute" (Printf.sprintf "the replacement for the variable %s does not have the variable's type" x.var_name)) theta;
    match theta with
    | [] -> fun tm -> ignore (term_certificate "substitute" tm); tm
    | _ ->
        (* Of several pairs for one variable the first applies, as
           {!Util.replacement_for} finds it. *)
        let rec first_pairs seen = function
          | [] -> []
          | ((_, x) as pair) :: rest ->
              if Variables.mem x seen then first_pairs seen rest else pair :: first_pairs (Variables.add x seen) rest in
        let traversal = create () in
        let pairs = representative traversal (first_pairs Variables.empty theta) in
        let filter = substitution_filter pairs in
        fun tm ->
          let result = substitute traversal filter pairs tm in
          ignore (term_certificate "substitute" result);
          result

let substitute theta tm = substitution theta tm

(** Raised by the plain instantiation on meeting two distinct variables
    with equal instances. *)
exception Collision

(** Tables of variables compared by contents. *)
module Variable_table = Hashtbl.Make (struct
  type t = var
  let equal = var_equal
  let hash v = v.var_hash
end)

(** Type instantiation, renaming bound variables that would be captured.

    Capture needs two distinct variables with equal instances, a binder and
    a variable free beneath it.  The plain instantiation renames nothing
    and raises {!Collision} on meeting a variable whose instance is that of
    another variable it has met; until then the result of a node does not
    depend on the binders above it, so each physically distinct node is
    instantiated once.  After a collision the careful instantiation starts
    again from the root.  It carries [renaming], a substitution of new
    binders for the bound variables it has renamed, restricted at each
    abstraction to the variables free in it, and replaces a variable by its
    renaming if it has one and by its instance otherwise.  It renames a
    binder exactly when the binder's instance is the image of a variable
    free in its abstraction, which would be captured, choosing the first
    variant by priming of the instance that is the image of none of them,
    and instantiates each body once.  Both return unchanged subterms
    themselves. *)
let instantiation =
  let rec plain results types instances tyin tm =
    Work_budget.step ();
    match tm with
    | Variable v -> let v' = plain_var types instances tyin v in if v' == v then tm else Variable v'
    | Constant (c, ty) ->
        let ty' = subst_type_memo "instantiate" types tyin ty in
        if ty' == ty then tm else Constant (c, ty')
    | Application (f, x, _) -> once results tm (fun () ->
        let f' = plain results types instances tyin f and x' = plain results types instances tyin x in
        if f' == f && x' == x then tm else comb "instantiate" f' x')
    | Abstraction (y, t, _) -> once results tm (fun () ->
        let y' = plain_var types instances tyin y and t' = plain results types instances tyin t in
        if y' == y && t' == t then tm else abs "instantiate" y' t')
  and plain_var types instances tyin v =
    let ty' = subst_type_memo "instantiate" types tyin v.var_ty in
    let v' = if ty' == v.var_ty then v else make_var v.var_name ty' in
    (match Variable_table.find_opt instances v' with
     | None -> Variable_table.add instances v' v
     | Some original -> if not (var_equal original v) then raise Collision);
    v'
  and once results tm compute =
    match Term_nodes.find_opt results tm with
    | Some result -> result
    | None -> let result = compute () in Term_nodes.add results tm result; result
  in
  (* The image of a variable: its renaming, or else its instance. *)
  let image types renaming tyin w =
    match List.find_opt (fun (_, x) -> var_equal x w) renaming with
    | Some (renamed, _) -> renamed
    | None -> let ty' = subst_type_memo "instantiate" types tyin w.var_ty in if ty' == w.var_ty then w else make_var w.var_name ty' in
  let open Renaming_traversal in
  let rec careful traversal types renaming tyin tm =
    Work_budget.step ();
    match tm with
    | Variable v -> let w = image types renaming tyin v in if w == v then tm else Variable w
    | Constant (c, ty) ->
        let ty' = subst_type_memo "instantiate" types tyin ty in
        if ty' == ty then tm else Constant (c, ty')
    | Application (f, x, _) -> memoised traversal renaming tm (fun () ->
        let f' = careful traversal types renaming tyin f and x' = careful traversal types renaming tyin x in
        if f' == f && x' == x then tm else comb "instantiate" f' x')
    | Abstraction (y, t, _) -> memoised traversal renaming tm (fun () ->
        let ty' = subst_type_memo "instantiate" types tyin y.var_ty in
        let y' = if ty' == y.var_ty then y else make_var y.var_name ty' in
        let renaming = restrict traversal renaming tm in
        let free = free_set traversal tm in
        (* Whether the image of [w] is [y']; it is named as [w] unless renamed. *)
        let captured w =
          match List.find_opt (fun (_, x) -> var_equal x w) renaming with
          | Some (renamed, _) -> var_equal renamed y'
          | None -> String.equal w.var_name y.var_name && type_equal (subst_type_memo "instantiate" types tyin w.var_ty) ty' in
        if Variables.exists captured free then
          let images = Variables.fold (fun w acc -> Variables.add (image types renaming tyin w) acc) free Variables.empty in
          let y'' = variant_outside images y' in
          abs "instantiate" y'' (careful traversal types (representative traversal ((y'', y) :: renaming)) tyin t)
        else
          let t' = careful traversal types renaming tyin t in
          if y' == y && t' == t then tm else abs "instantiate" y' t')
  in
  (* The instantiation [tyin] as a function on terms.  The terms it is
     applied to share one state, so subterms shared between them are
     instantiated once.  Results are shared across terms only because the
     table of instances is too: a term reusing a result met variables whose
     instances are all in the table already, so a collision with any of them
     is still detected, as the table holds the first original of each
     instance whichever term met it, and the term restarted carefully.  A
     careful instantiation, needed by one term only, is the one a plain
     instantiation gives where there is no collision, so all terms' results
     are what separate instantiations give. *)
  fun tyin ->
    match tyin with
    | [] -> fun tm -> ignore (term_certificate "instantiate" tm); tm
    | _ ->
        let types = Type_nodes.create 16 and results = Term_nodes.create 16 in
        let instances = Variable_table.create 16 in
        let traversal = lazy (create ()) in
        fun tm ->
          let result =
            try plain results types instances tyin tm
            with Collision ->
              let traversal = Lazy.force traversal in
              careful traversal types (representative traversal []) tyin tm in
          ignore (term_certificate "instantiate" result);
          result

let instantiate tyin tm = instantiation tyin tm

let is_eq_symbol s = s == eq_symbol

(** An equation between terms already known to have equal types. *)
let make_equation rule l r = comb rule (comb rule (constant_at eq_symbol (type_of l)) l) r

(** {2 Support} *)

let term_support tm = term_grade tm

(** Join of the grades [f x] over a list. *)
let joins f l = List.fold_left (fun g x -> World.join g (f x)) World.intuitionistic l

(** {2 Variable contexts}

    A theorem keeps its context as a set of variables ({!Variables})
    rather than a sorted list.  This changes the representation only: no
    rule accepts a premise, context or conclusion it rejected before, and
    each rule computes the same context, grade and certificate.  The
    argument rests on the invariant stated with {!Variables}.  The sorted
    list without duplicates that a context was is exactly {!Variables.elements}
    of its set, so {!context} lists what the list representation held; the
    union, removal, inclusion and membership the rules perform on lists
    agree element for element with the set operations, since the set finds
    a variable exactly when a {!term_equal} one is present; and a client's
    list is normalised by {!mk_ctx}, which still requires every entry to be
    a variable, as the sort and deduplication of the list did.  The
    certificate and support of a context are folded over its elements,
    which are the same elements in another order, and the joins are
    commutative and idempotent.  Where a set is shared with, or physically
    equal to, another, that only saves time: see {!Hashed_set}. *)

(** A list of variables as a context. *)
let mk_ctx rule vars =
  Variables.of_list (List.map (function
      | Variable v -> v
      | Constant _ | Application _ | Abstraction _ -> refuse rule "a context entry is not a variable") vars)

(** Union of two contexts. *)
let context_union = variable_union

(** Support of the types in a context. *)
let ctx_support ctx = Variables.fold (fun v support -> World.join support (type_support v.var_ty)) ctx World.intuitionistic

(** Whether a term is over a context. *)
let covers ctx tm = Variables.subset (free_variable_set tm) ctx

(** Variable contexts given to a rule.  The type is the set the rule works
    over, so a context is normalised once, when it is made, and only here is
    a list checked to hold variables alone. *)
module Context = struct
  type t = Variables.t
  let of_terms vars = mk_ctx "Context.of_terms" vars
  let to_terms set = List.map var_term (Variables.elements set)
end

(** A context [ctx] that a client gives a rule along with the syntax
    [terms], as the entries the rule must still certify (its [introduced])
    and the support it must still join.

    Soundness of the shortcut: where [ctx] lies within the free variables of
    one of [terms], each of its entries is a variable occurring in that term.
    The certificate and support of a term are joined from all of its parts,
    variables included ({!term_certificate}, {!comb}, {!abs}), so they contain
    the certificate and support of every entry.  Each caller certifies the
    term, or a term containing it, and joins its support, so the entries need
    not be folded again: nothing is returned to certify and the support is
    [I], the unit of the join.  The inclusion compares the sets by contents.
    The entries of any other context are certified and their supports
    joined. *)
let given_context ctx terms =
  if List.exists (fun tm -> Variables.subset ctx (free_variable_set tm)) terms then [], World.intuitionistic
  else Context.to_terms ctx, ctx_support ctx

(** {2 Theorems} *)

let context (Sequent sequent) =
  match sequent.listed with
  | Some listed -> listed
  | None ->
      let listed = List.map var_term (Variables.elements sequent.context) in
      sequent.listed <- Some listed;
      listed

let destruct_theorem (Sequent { hypotheses; conclusion; grade; _ } as th) = context th, hypotheses, conclusion, grade

let hypotheses (Sequent { hypotheses; _ }) = hypotheses

let conclusion (Sequent { conclusion; _ }) = conclusion

let grade (Sequent { grade; _ }) = grade

(* Report names only: nominal identities remain inside the kernel. *)
let axiom_dependencies (Sequent { certificate; _ }) =
  Certificate.axiom_dependencies certificate

(** {2 The recorded theory} *)

let axioms signature = Names.bindings signature.axioms |> List.map (fun (name, (_, th)) -> name, th)

let axiom signature name = Option.map snd (Names.find_opt name signature.axioms)

let definitions signature = Names.bindings signature.definitions

let definition signature name = Names.find_opt name signature.definitions

let type_definitions signature = Names.bindings signature.type_definitions

let type_definition signature name = Names.find_opt name signature.type_definitions

(** {2 The primitive rules} *)

(** The two sides of a theorem's conclusion, which must be an equation. *)
let equation_sides rule which = function
  | Application (Application (Constant (s, _), l, _), r, _) when is_eq_symbol s -> (l, r)
  | Variable _ | Constant _ | Application _ | Abstraction _ ->
      refuse rule ("the " ^ which ^ " theorem is not an equation")

(** The context a rule handed the syntax [tm] works over: the one given, with
    what {!given_context} leaves to certify and join, or [tm]'s own
    free-variable set, with nothing to certify and no support to join.  Each
    rule below argues that its conclusion covers the latter. *)
let term_context context tm =
  match context with
  | Some ctx -> let introduced, support = given_context ctx [ tm ] in ctx, introduced, support
  | None -> free_variable_set tm, [], World.intuitionistic

let reflexivity ?context tm =
  (* The conclusion [tm = tm] is certified and [tm]'s support joined, which
     cover a context that is [tm]'s free-variable set: every entry of that
     set is a variable occurring in [tm], whose certificate and support
     contain the variable's.  So with no context given, the result is the
     theorem the rule gives when handed [free_set tm]. *)
  let ctx, introduced, support = term_context context tm in
  if not (covers ctx tm) then refuse "reflexivity" "the term has a free variable outside the context"
  else sequent "reflexivity" ~introduced
    ~context:ctx
    ~hypotheses:[]
    ~grade:(World.join support (term_support tm))
    (make_equation "reflexivity" tm tm)

let transitivity th1 th2 =
  let (Sequent { context = c1; hypotheses = a1; conclusion = e1; grade = g1; _ }) = th1
  and (Sequent { context = c2; hypotheses = a2; conclusion = e2; grade = g2; _ }) = th2 in
  let l, m1 = equation_sides "transitivity" "first" e1 and m2, r = equation_sides "transitivity" "second" e2 in
  if not (alpha_equal m1 m2) then refuse "transitivity" "the middle terms are not alpha-equivalent"
  else
    sequent "transitivity" ~premises:[th1; th2]
      ~context:(context_union c1 c2)
      ~hypotheses:(term_union a1 a2)
      ~grade:(World.join g1 g2)
      (make_equation "transitivity" l r)

let congruence_of_applications node th1 th2 =
  let (Sequent { context = c1; hypotheses = a1; conclusion = e1; grade = g1; _ }) = th1
  and (Sequent { context = c2; hypotheses = a2; conclusion = e2; grade = g2; _ }) = th2 in
  let l1, r1 = equation_sides "application_congruence" "first" e1 and l2, r2 = equation_sides "application_congruence" "second" e2 in
  match type_of r1 with
  | Type_application (s, [ ty; _ ], _) when s == fun_symbol ->
      if not (type_equal ty (type_of r2)) then
        refuse "application_congruence" "the argument's type is not the function's domain"
      else
        (* A node whose parts are physically [l1] and [l2] is the term
           [comb] would build from them: terms are private, so the node was
           built by [comb] from those parts, and its summary is theirs.  Only
           its identity differs from a new node's, and identity is not
           structure.  Reusing it changes no conclusion, but keeps the left
           side the caller's own term, which later comparisons meet
           physically rather than walking as a separate copy. *)
        let left = match node with
          | Some (Application (f, x, _) as node) when f == l1 && x == l2 -> node
          | Some (Variable _ | Constant _ | Application _ | Abstraction _) | None ->
              comb "application_congruence" l1 l2 in
        sequent "application_congruence" ~premises:[th1; th2]
          ~context:(context_union c1 c2)
          ~hypotheses:(term_union a1 a2)
          ~grade:(World.join g1 g2)
          (make_equation "application_congruence" left (comb "application_congruence" r1 r2))
  | Type_variable _ | Type_application _ ->
      refuse "application_congruence" "the first theorem does not equate functions"

let application_congruence th1 th2 = congruence_of_applications None th1 th2

let application_congruence_at node th1 th2 = congruence_of_applications (Some node) th1 th2

let abstraction_congruence binder th =
  let (Sequent { context = ctx; hypotheses = asl; conclusion = c; grade = g; _ }) = th in
  let v = match binder with
    | Variable v -> v
    | Constant _ | Application _ | Abstraction _ -> refuse "abstraction_congruence" "the binder is not a variable" in
  let l, r = equation_sides "abstraction_congruence" "given" c in
  if List.exists (fun hypothesis -> Variables.mem v (free_variable_set hypothesis)) asl then
    refuse "abstraction_congruence" "the variable is free in a hypothesis"
  else
    (* Removing [v] returns the context itself exactly when [v] is not in
       it, so the test below is the membership test. *)
    let ctx' = Variables.remove v ctx in
    let g' = if ctx' != ctx then g else World.join g (type_support v.var_ty) in
    sequent "abstraction_congruence" ~premises:[th]
      ~context:ctx'
      ~hypotheses:asl
      ~grade:g'
      (make_equation "abstraction_congruence" (abs "abstraction_congruence" v l) (abs "abstraction_congruence" v r))

let beta ?context tm =
  match tm with
  | Application (Abstraction (v, bod, _), Variable w, _) when var_equal v w ->
      (* The conclusion [tm = bod] is certified and [tm]'s support joined,
         which cover a context that is [tm]'s free-variable set, each of
         whose entries occurs in [tm].  So with no context given, the
         result is the theorem the rule gives when handed [free_set tm]. *)
      let ctx, introduced, support = term_context context tm in
      if not (covers ctx tm) then refuse "beta" "the term has a free variable outside the context"
      else
        sequent "beta" ~introduced
          ~context:ctx
          ~hypotheses:[]
          ~grade:(World.join support (term_support tm))
          (make_equation "beta" tm bod)
  | Variable _ | Constant _ | Application _ | Abstraction _ ->
      refuse "beta" "the term is not an abstraction applied to its own bound variable"

let assume ?context tm =
  (* The conclusion [tm] is certified and its support joined, which cover a
     context that is [tm]'s free-variable set, each of whose entries occurs
     in [tm].  So with no context given, the result is the theorem the rule
     gives when handed [free_set tm]. *)
  let ctx, introduced, support = term_context context tm in
  if not (type_equal (type_of tm) prop_type) then refuse "assume" "the term is not a proposition"
  else if not (covers ctx tm) then refuse "assume" "the term has a free variable outside the context"
  else sequent "assume" ~introduced
    ~context:ctx
    ~hypotheses:[ tm ]
    ~grade:(World.join support (term_support tm))
    tm

let equality_modus_ponens th1 th2 =
  let (Sequent { context = c1; hypotheses = a1; conclusion = eq; grade = g1; _ }) = th1
  and (Sequent { context = c2; hypotheses = a2; conclusion = c; grade = g2; _ }) = th2 in
  let l, r = equation_sides "equality_modus_ponens" "first" eq in
  if not (alpha_equal l c) then
    refuse "equality_modus_ponens" "the equation's left side is not alpha-equivalent to the second theorem's conclusion"
  else sequent "equality_modus_ponens" ~premises:[th1; th2]
    ~context:(context_union c1 c2)
    ~hypotheses:(term_union a1 a2)
    ~grade:(World.join g1 g2)
    r

let deduction_antisymmetry th1 th2 =
  let (Sequent { context = c1; hypotheses = a1; conclusion = p; grade = g1; _ }) = th1
  and (Sequent { context = c2; hypotheses = a2; conclusion = q; grade = g2; _ }) = th2 in
  let a1' = term_remove q a1 and a2' = term_remove p a2 in
  sequent "deduction_antisymmetry" ~premises:[th1; th2]
    ~context:(context_union c1 c2)
    ~hypotheses:(term_union a1' a2')
    ~grade:(World.join g1 g2)
    (make_equation "deduction_antisymmetry" p q)

let instantiate_type_variables theta th =
  let (Sequent { context = ctx; hypotheses = asl; conclusion = c; grade = g; _ }) = th in
  let inst_fn = instantiation theta in
  (* A context variable is never applied to a compound term, so it goes
     through the type substitution alone and does not enter the state shared
     by the hypotheses and conclusion, which would collide variables made
     equal by the instantiation in the context but not in those terms. *)
  let types = lazy (Type_nodes.create 8) in
  let context_image v =
    let ty' = match theta with
      | [] -> v.var_ty
      | _ -> subst_type_memo "instantiate_type_variables" (Lazy.force types) theta v.var_ty in
    if ty' == v.var_ty then v else make_var v.var_name ty' in
  (* A context none of whose types changes is the premise's own set. *)
  let images = Variables.fold (fun v images -> (v, context_image v) :: images) ctx [] in
  let context = if List.for_all (fun (v, image) -> v == image) images then ctx
    else List.fold_left (fun context (_, image) -> Variables.add image context) Variables.empty images in
  sequent "instantiate_type_variables" ~premises:[th]
    ~dependencies:(List.fold_left (fun acc (ty, _) ->
        union_certificate "instantiate_type_variables" acc (type_certificate ty)) Certificate.empty theta)
    ~context
    ~hypotheses:(map_hypotheses inst_fn asl)
    ~grade:(World.join g (joins (fun (ty, _) -> type_support ty) theta))
    (inst_fn c)

let instantiate_variables ?context theta th =
  let (Sequent { context = ctx; hypotheses = asl; conclusion = c; grade = g; _ }) = th in
  let kept = variables_without ctx (List.map snd theta) in
  let free = List.fold_left (fun acc (t, _) -> variable_union acc (free_variable_set t)) Variables.empty theta in
  let ctx', introduced, support =
    match context with
    | Some ctx' ->
        (* Every replacement is certified, as [dependencies], and its
           support joined, which cover a new context within the
           free-variable set of one of them. *)
        let introduced, support = given_context ctx' (List.map fst theta) in
        ctx', introduced, support
    | None ->
        (* The least context the checks below accept: the entries of the
           old context that are not replaced, and the free variables of the
           replacements.  The former are entries of the premise, whose
           certificate contains theirs; the latter are covered by the
           replacements' certificates and supports, as above.  The supports
           of the kept entries are joined as a given context's are, though
           the premise's grade already reaches them, as every sequent's grade
           reaches the supports of its context.  So the grade and certificate
           are those the rule gives when handed this context. *)
        variable_union kept free, [], ctx_support kept in
  if not (Variables.subset free ctx') then
    refuse "instantiate_variables" "a replacement has a free variable outside the new context"
  (* Each entry of the old context is kept in the new one or replaced. *)
  else if not (Variables.subset kept ctx') then
    refuse "instantiate_variables"
      (Printf.sprintf "the context variable %s is neither replaced nor kept in the new context"
         (String.concat ", " (List.map (fun dropped -> dropped.var_name)
                                (List.sort var_compare (Variables.difference kept ctx')))))
  else
    let inst_fn = substitution theta in
    sequent "instantiate_variables" ~premises:[th] ~introduced
      ~dependencies:(List.fold_left (fun acc (tm, _) ->
          union_certificate "instantiate_variables" acc (term_certificate "instantiate_variables" tm)) Certificate.empty theta)
      ~context:ctx'
      ~hypotheses:(map_hypotheses inst_fn asl)
      ~grade:(World.join g (World.join support (joins (fun (t, _) -> term_support t) theta)))
      (inst_fn c)

let lift g' th =
  let (Sequent { context = ctx; hypotheses = asl; conclusion = c; grade = g; _ }) = th in
  if not (World.leq g g') then refuse "lift" "the target grade is not above the theorem's grade"
  else sequent "lift" ~premises:[th] ~context:ctx ~hypotheses:asl ~grade:g' c

(** {2 Syntax for the kernel's own statements} *)

(** A binary propositional connective applied to two propositions. *)
let binop rule signature name l r =
  comb rule (comb rule (Constant (get_const_decl rule signature name, fun_ty prop_type (fun_ty prop_type prop_type))) l) r

(** A binder constant applied to an abstraction. *)
let binder rule signature name v body =
  comb rule (Constant (get_const_decl rule signature name, fun_ty (fun_ty v.var_ty prop_type) prop_type)) (abs rule v body)

(** {2 Declarations} *)

(** Whether every type variable of a list occurs in a type. *)
let type_variables_within variables ty =
  Util.subset ~compare:type_compare (List.sort_uniq type_compare variables) (List.sort_uniq type_compare (type_variables ty))

let new_basic_definition signature tm =
  let rule = "new_basic_definition" in
  require_certificate rule "the definition" signature (term_certificate rule tm);
  match tm with
  | Application (Application (Constant (s, _), Variable { var_name = cname; var_ty = ty; _ }, _), r, _) when is_eq_symbol s ->
      if not (Variables.is_empty (free_variable_set r)) then refuse rule "the defining term has free variables"
      else if not (type_variables_within (term_type_variables r) ty) then
        refuse rule "a type variable of the defining term is not in the constant's type"
      else
        let support = term_support r in
        let signature = add_const rule signature cname ty support (term_certificate rule r) in
        let constant = Constant (get_const_decl rule signature cname, ty) in
        let dth = sequent rule
          ~context:Variables.empty
          ~hypotheses:[]
          ~grade:support
          (make_equation rule constant r) in
        { signature with definitions = Names.add cname dth signature.definitions }, dth
  | Variable _ | Constant _ | Application _ | Abstraction _ ->
      refuse rule "the term is not an equation with a variable on the left"

let new_specification signature name th =
  let rule = "new_specification" in
  let Sequent { certificate = dependencies; _ } = th in
  require_certificate rule "the theorem" signature dependencies;
  let (Sequent { context = ctx; hypotheses = asl; conclusion = c; grade = g; _ }) = th in
  if not (Variables.is_empty ctx && List.is_empty asl) then refuse rule "the theorem is not closed"
  else
    match c with
    | Application (Constant (s, _), p, _) when s == get_const_decl rule signature "?!" -> (
        match type_of p with
        | Type_application (arrow, [ ty; _ ], _) when arrow == fun_symbol ->
            if not (type_variables_within (term_type_variables p) ty) then
              refuse rule "a type variable of the predicate is not in the constant's type"
            else
              let support = World.join g (term_support p) in
              let signature = add_const rule signature name ty support dependencies in
              let k = Constant (get_const_decl rule signature name, ty) in
              let body = match p with Abstraction (x, b, _) -> substitute [ (k, x) ] b | Variable _ | Constant _ | Application _ -> comb rule p k in
              let th = sequent rule ~premises:[th] ~context:Variables.empty ~hypotheses:[] ~grade:support body in
              { signature with definitions = Names.add name th signature.definitions }, th
        (* Not reached: [p] type-checked against ?! : (α → bool) → bool, which
           [initial] fixes and no declaration can replace.  A refusal, like
           every other conclusion that is not a unique existence. *)
        | Type_variable _ | Type_application _ ->
            refuse rule "the theorem is not a unique existence")
    | Variable _ | Constant _ | Application _ | Abstraction _ ->
        refuse rule "the theorem is not a unique existence"

let new_basic_type_definition signature ~type_name ~rep_name ~parameters p =
  let rule = "new_basic_type_definition" in
  require_certificate rule "the predicate" signature (term_certificate rule p);
  if String.equal type_name "" then refuse rule "the type name is empty"
  else if String.equal rep_name "" then refuse rule "the representation name is empty"
  else if Names.mem type_name signature.type_index then
    refuse rule ("type " ^ type_name ^ " is already declared")
  else if Names.mem rep_name signature.const_index then
    refuse rule ("constant " ^ rep_name ^ " is already declared")
  else if not (Variables.is_empty (free_variable_set p)) then refuse rule "the predicate has free variables"
  else
    let host =
      match type_of p with
      | Type_application (f, [ h; Type_application (b, [], _) ], _) when f == fun_symbol && b == prop_symbol -> h
      | Type_variable _ | Type_application _ -> refuse rule "the term is not a predicate"
    in
    if not (List.for_all is_type_variable parameters) then refuse rule "a parameter is not a type variable";
    let sorted = List.sort_uniq type_compare parameters in
    if List.compare_lengths sorted parameters <> 0 then refuse rule "a parameter is listed more than once";
    if not (List.equal type_equal sorted (List.sort type_compare (term_type_variables p))) then
      refuse rule "the parameters are not exactly the predicate's type variables";
    let support = term_support p in
    let signature = add_type rule signature type_name (List.length parameters) support (term_certificate rule p) in
    let newty = type_application rule (get_type_decl rule signature type_name) parameters in
    let repty = fun_ty newty host in
    let signature = add_const rule signature rep_name repty support (term_certificate rule p) in
    let rep = Constant (get_const_decl rule signature rep_name, repty) in
    let a = make_variable ("a", newty) and b = make_variable ("b", newty) in
    let r = make_variable ("r", host) and s = make_variable ("s", newty) in
    let forall_tm v = binder rule signature "!" (to_variable v) and exists_tm v = binder rule signature "?" (to_variable v) in
    let imp_tm = binop rule signature "==>" and eq = make_equation rule and ( $ ) = comb rule in
    let injective = forall_tm a (forall_tm b (imp_tm (eq (rep $ a) (rep $ b)) (eq a b))) in
    let range = forall_tm r (eq (p $ r) (exists_tm s (eq (rep $ s) r))) in
    let ith = sequent rule ~context:Variables.empty ~hypotheses:[] ~grade:support injective in
    let rth = sequent rule ~context:Variables.empty ~hypotheses:[] ~grade:support range in
    { signature with type_definitions = Names.add type_name (rep_name, ith, rth) signature.type_definitions }, (ith, rth)

(** {2 The initial theory} *)

(** The foundational declarations are constructed once in a local builder.
    All subsequent declarations return immutable extensions. *)
let initial =
  let rule = "initial" in
  let signature = ref {
    type_index = Names.of_seq (List.to_seq ["fun", fun_symbol; "prop", prop_symbol]);
    const_index = Names.singleton "=" eq_symbol;
    axioms = Names.empty; definitions = Names.empty; type_definitions = Names.empty;
    certificate = eq_symbol.certificate; declarations = List.length (Certificate.difference eq_symbol.certificate Certificate.empty) } in
  let ( $ ) = comb rule and lam v = abs rule (to_variable v) and eq = make_equation rule in
  let constant name = let s = get_const_decl rule !signature name in Constant (s, fst (const_info s)) in
  let var name ty = make_variable (name, ty) in
  let p = var "p" prop_type and q = var "q" prop_type and r = var "r" prop_type in
  let pa = var "p" (fun_ty alpha_type prop_type) in
  let x = var "x" alpha_type and y = var "y" alpha_type in
  let define name body =
    signature := fst (new_basic_definition !signature (eq (var name (type_of body)) body))
  in
  let identity = lam p p in
  define "T" (eq identity identity);
  let t = constant "T" in
  let f = var "f" (fun_ty prop_type (fun_ty prop_type prop_type)) in
  define "/\\" (lam p (lam q (eq (lam f (f $ p $ q)) (lam f (f $ t $ t)))));
  let binop name = binop rule !signature name in
  let binder name v = binder rule !signature name (to_variable v) in
  let forall_tm v b = binder "!" v b in
  let exists_tm v b = binder "?" v b in
  let imp_tm p q = binop "==>" p q in
  let conj = binop "/\\" in
  define "==>" (lam p (lam q (eq (conj p q) p)));
  define "!" (lam pa (eq pa (lam x t)));
  define "?" (lam pa (forall_tm q (imp_tm (forall_tm x (imp_tm (pa $ x) q)) q)));
  define "\\/" (lam p (lam q (forall_tm r (imp_tm (imp_tm p r) (imp_tm (imp_tm q r) r)))));
  define "F" (forall_tm p p);
  let falsity_term = constant "F" in
  define "~" (lam p (imp_tm p falsity_term));
  define "?!"
    (lam pa
       (conj
          (constant "?" $ pa)
          (forall_tm x (forall_tm y (imp_tm (conj (pa $ x) (pa $ y)) (eq x y))))));
  let disj = binop "\\/" in
  let neg a = constant "~" $ a in
  let uexists_tm = binder "?!" in
  let foralls vs body = List.fold_right forall_tm vs body in
  let rec conjs = function
    | [] -> t
    | [ c ] -> c
    | c :: cs -> conj c (conjs cs)
  in
  (* The natural numbers object. *)
  signature := add_type rule !signature "nat" 0 World.intuitionistic Certificate.empty;
  let nat = type_application rule (get_type_decl rule !signature "nat") [] in
  signature := add_const rule !signature "Zero" nat World.intuitionistic Certificate.empty;
  signature := add_const rule !signature "Suc" (fun_ty nat nat) World.intuitionistic Certificate.empty;
  let zero = constant "Zero" in
  let suc a = constant "Suc" $ a in
  let n = var "n" nat in
  (* The schemas. *)
  let axiom w name tm =
    let symbol = fresh_symbol rule (Axiom_name name) (Axiom_declaration tm) (term_certificate rule tm) in
    let th = sequent rule ~dependencies:symbol.certificate
      ~context:Variables.empty
      ~hypotheses:[]
      ~grade:(World.join w (term_support tm))
      tm in
    signature := { !signature with axioms = Names.add name (symbol, th) !signature.axioms;
      certificate = union_certificate rule !signature.certificate symbol.certificate;
      declarations = !signature.declarations + 1 }
  in
  let tv = var "t" (fun_ty alpha_type beta_type) in
  axiom World.intuitionistic "eta_ax" (forall_tm tv (eq (lam x (tv $ x)) tv));
  let rel = var "r" (fun_ty alpha_type (fun_ty beta_type prop_type)) in
  let yb = var "y" beta_type and fab = var "f" (fun_ty alpha_type beta_type) in
  let functional quantifier =
    forall_tm rel
      (imp_tm
         (forall_tm x (quantifier yb (rel $ x $ yb)))
         (exists_tm fab (forall_tm x (rel $ x $ (fab $ x)))))
  in
  axiom World.intuitionistic "unique_choice" (functional uexists_tm);
  let pn = var "p" (fun_ty nat prop_type) in
  axiom World.intuitionistic "nat_induction"
    (forall_tm pn
       (imp_tm
          (conj (pn $ zero) (forall_tm n (imp_tm (pn $ n) (pn $ suc n))))
          (forall_tm n (pn $ n))));
  let fna = var "f" (fun_ty nat alpha_type) in
  let step = var "step" (fun_ty nat (fun_ty alpha_type alpha_type)) in
  axiom World.intuitionistic "nat_recursion"
    (foralls [ x; step ]
       (uexists_tm fna
          (conj
             (eq (fna $ zero) x)
             (forall_tm n (eq (fna $ suc n) (step $ n $ (fna $ n)))))));
  axiom World.kreisel_putnam "kreisel_putnam"
    (foralls [ p; q; r ]
       (imp_tm (imp_tm (neg p) (disj q r)) (disj (imp_tm (neg p) q) (imp_tm (neg p) r))));
  axiom World.weak_excluded_middle "weak_excluded_middle"
    (forall_tm p (disj (neg p) (neg (neg p))));
  axiom World.prelinearity "prelinearity" (foralls [ p; q ] (disj (imp_tm p q) (imp_tm q p)));
  axiom World.smetanich "smetanich" (foralls [ p; q ] (disj p (disj (imp_tm p q) (neg q))));
  axiom World.classical "excluded_middle" (forall_tm p (disj p (neg p)));
  let rn = var "r" (fun_ty nat (fun_ty alpha_type prop_type)) in
  axiom World.countable_choice "countable_choice"
    (forall_tm rn
       (imp_tm
          (forall_tm n (exists_tm x (rn $ n $ x)))
          (exists_tm fna (forall_tm n (rn $ n $ (fna $ n))))));
  let raa = var "r" (fun_ty alpha_type (fun_ty alpha_type prop_type)) in
  axiom World.dependent_choice "dependent_choice"
    (forall_tm raa
       (imp_tm
          (forall_tm x (exists_tm y (raa $ x $ y)))
          (forall_tm x
             (exists_tm fna
                (conj
                   (eq (fna $ zero) x)
                   (forall_tm n (raa $ (fna $ n) $ (fna $ suc n))))))));
  (* The Boolean prime ideal theorem in predicate form: at C a predicate
     preserving the Boolean operations is a bool-valued homomorphism.  The
     algebra and filter conditions are hypotheses, since the operations are
     arbitrary parameters. *)
  let bzero = var "zero" beta_type and bone = var "one" beta_type in
  let meet = var "meet" (fun_ty beta_type (fun_ty beta_type beta_type)) in
  let join = var "join" (fun_ty beta_type (fun_ty beta_type beta_type)) in
  let cmpl = var "complement" (fun_ty beta_type beta_type) in
  let filt = var "filter" (fun_ty beta_type prop_type) and u = var "u" (fun_ty beta_type prop_type) in
  let bx = var "x" beta_type and by = var "y" beta_type and bz = var "z" beta_type in
  let bin op a b = op $ a $ b in
  let laws op other unit bound =
    [ foralls [ bx; by ] (eq (bin op bx by) (bin op by bx));
      foralls [ bx; by; bz ] (eq (bin op (bin op bx by) bz) (bin op bx (bin op by bz)));
      forall_tm bx (eq (bin op bx bx) bx);
      forall_tm bx (eq (bin op bx unit) bx);
      forall_tm bx (eq (bin op bx bound) bound);
      foralls [ bx; by ] (eq (bin op bx (bin other bx by)) bx);
      foralls [ bx; by; bz ]
        (eq (bin op bx (bin other by bz)) (bin other (bin op bx by) (bin op bx bz)));
      forall_tm bx (eq (bin op bx (cmpl $ bx)) bound) ]
  in
  let algebra = conjs (laws meet join bone bzero @ laws join meet bzero bone) in
  let fx = filt $ bx and fy = filt $ by in
  let proper =
    conjs
      [ filt $ bone;
        neg (filt $ bzero);
        foralls [ bx; by ] (imp_tm (conj fx fy) (filt $ bin meet bx by));
        foralls [ bx; by ] (imp_tm (conj fx (eq (bin meet bx by) bx)) fy) ]
  in
  let ux = u $ bx and uy = u $ by in
  let hom =
    conjs
      [ eq (u $ bzero) falsity_term;
        eq (u $ bone) t;
        foralls [ bx; by ] (eq (u $ bin meet bx by) (conj ux uy));
        foralls [ bx; by ] (eq (u $ bin join bx by) (disj ux uy));
        forall_tm bx (eq (u $ (cmpl $ bx)) (neg ux));
        forall_tm bx (imp_tm fx ux) ]
  in
  axiom World.boolean_prime_ideal "boolean_prime_ideal"
    (foralls [ bzero; bone; meet; join; cmpl; filt ]
       (imp_tm (conj algebra proper) (exists_tm u hom)));
  axiom World.choice "choice" (functional exists_tm);
  !signature

module Signature = struct
  type t = signature

  let initial = initial

  let admits signature (Sequent { certificate; _ }) = admits_certificate signature certificate

  let admits_term signature tm =
    match term_certificate "admits_term" tm with
    | certificate -> admits_certificate signature certificate
    | exception Refused _ -> false

  let admits_type signature ty = admits_certificate signature (type_certificate ty)

  let same_declarations a b = Certificate.equal a.certificate b.certificate

  let declarations signature = signature.declarations

  (** A signature whose certificate contains another's declares all of its
      declarations, and the indexes record exactly the declared names with
      their unique entries, so it is their join.  Only the smaller can be
      contained in the larger, unless the two declare the same, so only
      that is tested.  A successful union gives no name two identities,
      and every table entry is added in the same step as its declaring
      symbol, so the names both sides declare carry the same entries: only
      those the smaller declares beyond the larger need copying, into the
      larger's tables, which are kept. *)
  let merge a b =
    if a == b then a else
    let into, from = if a.declarations >= b.declarations then a, b else b, a in
    if Certificate.subset from.certificate into.certificate then into
    else
      let certificate = union_certificate "merge" a.certificate b.certificate in
      let added = Certificate.difference from.certificate into.certificate in
      let copy name from into = match Names.find_opt name from with
        | Some entry -> Names.add name entry into | None -> into in
      List.fold_left (fun signature (key : Certificate.key) -> match key with
          | Type_name name -> { signature with type_index = copy name from.type_index signature.type_index;
                                               type_definitions = copy name from.type_definitions signature.type_definitions }
          | Constant_name name -> { signature with const_index = copy name from.const_index signature.const_index;
                                                   definitions = copy name from.definitions signature.definitions }
          | Axiom_name name -> { signature with axioms = copy name from.axioms signature.axioms })
        { into with certificate; declarations = into.declarations + List.length added } added

  let declared_since ~origin signature =
    List.fold_right (fun key (types, constants) ->
        match key with
        | Certificate.Type_name name -> name :: types, constants
        | Constant_name name -> types, name :: constants
        | Axiom_name _ -> types, constants)
      (Certificate.difference signature.certificate origin.certificate) ([], [])
    |> fun (types, constants) -> List.sort String.compare types, List.sort String.compare constants
end

(** {2 Shared syntax}

    Theorems made apart hold their own copies of what their statements have
    in common, such as [x ≤ y] at one type.  The table below holds one node
    of each structure that has been interned and that something still holds:
    a node whose parts are interned is looked up, and the node found, which
    is structurally equal to it, is used in its place.  Interning changes no
    result: types and terms are compared by structure, physical equality
    only ever being a shortcut.

    The table is shared by every domain, in shards chosen by a node's hash,
    each behind its own lock, and weak, so that a node nothing else holds is
    collected.  The ordinary constructors never consult it: proof search
    pays nothing for it.  Theory images intern what they build, and
    {!share} re-presents what a theory keeps. *)
module Interned = struct
  module Types = Weak.Make (struct
    type t = simple_type
    let equal left right = match left, right with
      | Type_variable x, Type_variable y -> String.equal x y
      | Type_application (s, xs, _), Type_application (t, ys, _) ->
          symbol_equal s t && List.equal ( == ) xs ys
      | (Type_variable _ | Type_application _), _ -> false
    let hash = type_hash
  end)

  (* A variable, and an abstraction's binder, is equal to one of the same
     name over the same interned type. *)
  module Terms = Weak.Make (struct
    type t = term
    let equal left right = match left, right with
      | Variable v, Variable w -> String.equal v.var_name w.var_name && v.var_ty == w.var_ty
      | Constant (c, s), Constant (d, t) -> symbol_equal c d && s == t
      | Application (f, x, _), Application (g, y, _) -> f == g && x == y
      | Abstraction (v, x, _), Abstraction (w, y, _) -> String.equal v.var_name w.var_name && v.var_ty == w.var_ty && x == y
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false
    let hash = term_hash
  end)

  type shard = { lock : Mutex.t; types : Types.t; terms : Terms.t }

  let shard_count = 64

  let shards = Array.init shard_count (fun _ -> { lock = Mutex.create (); types = Types.create 256; terms = Terms.create 1024 })

  (* The hash's high bits choose the shard, its low bits the bucket. *)
  let shard hash = shards.((hash lsr 24) land (shard_count - 1))

  (** The interned type structurally equal to [ty], whose arguments must be
      interned already. *)
  let type_ ty =
    let { lock; types; _ } = shard (type_hash ty) in
    Mutex.protect lock (fun () -> Types.merge types ty)

  (** The interned term structurally equal to [tm], whose parts, types and
      binder must be interned already. *)
  let term tm =
    let { lock; terms; _ } = shard (term_hash tm) in
    Mutex.protect lock (fun () -> Terms.merge terms tm)
end

(** One traversal interning syntax: each node is interned once its parts
    are, physically shared nodes are visited once, and a node whose parts
    are already interned is not rebuilt.  The ordinary constructors rebuild
    a node over its interned parts, recording its summary afresh.  Nothing
    is charged: what is interned was charged when it was made. *)
let interning types terms =
  let rec ty t =
    match Type_nodes.find_opt types t with
    | Some interned -> interned
    | None ->
        let interned = match t with
          | Type_variable _ -> Interned.type_ t
          | Type_application (symbol, args, _) ->
              let args' = List.map ty args in
              Interned.type_ (if List.for_all2 ( == ) args args' then t else type_application "share" symbol args') in
        Type_nodes.add types t interned;
        interned in
  let rec term tm =
    match Term_nodes.find_opt terms tm with
    | Some interned -> interned
    | None ->
        let interned = match tm with
          | Variable v ->
              let ty' = ty v.var_ty in
              Interned.term (if ty' == v.var_ty then tm else Variable (make_var v.var_name ty'))
          | Constant (symbol, t) ->
              let t' = ty t in
              Interned.term (if t' == t then tm else Constant (symbol, t'))
          | Application (f, x, _) ->
              let f' = term f and x' = term x in
              Interned.term (if f' == f && x' == x then tm else comb "share" f' x')
          | Abstraction (v, body, _) ->
              let ty' = ty v.var_ty in
              let v' = if ty' == v.var_ty then v else make_var v.var_name ty' and body' = term body in
              Interned.term (if v' == v && body' == body then tm else abs "share" v' body') in
        Term_nodes.add terms tm interned;
        interned in
  term

let fresh_interning () = interning (Type_nodes.create 64) (Term_nodes.create 256)

let share_term tm = fresh_interning () tm

(** The theorem itself, with its hypotheses and conclusion made of interned
    nodes: each is structurally equal to the one it replaces, and the
    context, grade and certificate are the theorem's own, so this is the
    same judgement, presented anew, and no inference.  Hypotheses keep
    their order, which depends on structure alone.  The context is kept as
    it is: a context is a hash-consed set already, which an equal set
    replaces wherever one is made ({!Hashed_set}). *)
let share_with term (Sequent { context; hypotheses; conclusion; grade; certificate; _ } as th) =
  let conclusion' = term conclusion and hypotheses' = List.map term hypotheses in
  let same_hypotheses = List.for_all2 ( == ) hypotheses hypotheses' in
  if conclusion' == conclusion && same_hypotheses then th
  else Sequent { context; hypotheses = (if same_hypotheses then hypotheses else hypotheses');
                 conclusion = conclusion'; grade; certificate; listed = None }

let share th = share_with (fresh_interning ()) th

let make_sharer () =
  let types = Type_nodes.create 64 and terms = Term_nodes.create 256 in
  let intern = interning types terms in
  let owner = Domain.self () in
  fun th ->
    if Domain.self () != owner then invalid_arg "Kernel.make_sharer: used on a domain other than its creator's";
    let shared = share_with intern th in
    (* A large theorem keeps the same memo throughout its traversal.
       Between theorems, keep only a bounded set of earlier nodes. *)
    if Type_nodes.length types > 1024 || Term_nodes.length terms > 8192 then (
      Type_nodes.reset types;
      Term_nodes.reset terms);
    shared

(** {2 Theory images}

    An image records theorems so that a later process can admit them without
    their derivations.  Admission is an explicit trust step: it believes that
    the bytes record theorems this kernel derived.  It checks everything that
    can be checked cheaply.  Every type and term is rebuilt through the
    checked constructors against the receiving signature, so it is well
    formed and uses only that signature's declarations; a theorem's context
    entries are variables, its hypotheses and conclusion are propositions over
    its context, and its grade lies above the support of everything its
    certificate names.

    Names are resolved in the receiving signature, so a name must still mean
    what it meant when the theorem was proved.  Every declaration a theorem
    depends on is recorded with a fingerprint of its meaning: a structural
    digest of its defining theorem, generic type and support, in which the
    declarations it mentions appear by their own fingerprints.  A recorded
    fingerprint must equal the receiving declaration's, so a declaration that
    was redefined, or one of whose dependencies was, refuses the theorem.
    Stamps, allocation order and source positions never enter a fingerprint.

    The certificate of an admitted theorem joins those of the receiving
    declarations it records: those its statement mentions, those its proof
    used without leaving them visible, and every foundational axiom it
    depended on.  Its actual axiom dependencies therefore contain the recorded
    ones, and its grade is the recorded grade, never lowered. *)
module Image = struct
  let format = 3

  let disabled_flag = Atomic.make false
  let minted = Atomic.make 0

  type authority = Authority

  let claimed = Atomic.make false

  let claim () =
    if Atomic.exchange claimed true then failwith "image: the authority to admit stored theorems is already held";
    Authority

  let disable () = Atomic.set disabled_flag true
  let disabled () = Atomic.get disabled_flag
  let admitted () = Atomic.get minted

  let recorded_alike (Sequent left as first) (Sequent right as second) =
    first == second
    || (term_equal left.conclusion right.conclusion && List.equal term_equal left.hypotheses right.hypotheses
        && Variables.equal left.context right.context && World.equal left.grade right.grade
        && Certificate.equal left.certificate right.certificate)

  (* {3 Fingerprints} *)

  let world_of_code code =
    match World.of_index code with Some world -> world | None -> refuse "image" "a grade is not a world"

  (** A digest of length-prefixed fields, so that no two field lists share one. *)
  let digest fields =
    let buffer = Buffer.create 128 in
    List.iter (fun field ->
        Buffer.add_string buffer (string_of_int (String.length field));
        Buffer.add_char buffer ':';
        Buffer.add_string buffer field) fields;
    Digest.BLAKE256.string (Buffer.contents buffer)

  let world_field world = string_of_int (World.index world)

  (* The fingerprints of declarations, by symbol.  A stamp names one
     declaration, made once with its defining theorem, so its fingerprint
     never changes and a race only repeats the computation.  The tables are
     weak in the symbol, so a fingerprint goes with its declaration, and
     sharded by stamp, so that domains fingerprinting different
     declarations seldom wait for each other. *)
  module Prints (Kind : sig type t end) = struct
    module Table = Ephemeron.K1.Make (struct
      type t = Kind.t symbol
      let equal (left : t) (right : t) = left.stamp = right.stamp
      let hash (symbol : t) = symbol.stamp
    end)

    let shards = Array.init 16 (fun _ -> Mutex.create (), Table.create 64)

    let shard (symbol : Kind.t symbol) = shards.(symbol.stamp land 15)

    let remembered symbol = let lock, table = shard symbol in Mutex.protect lock (fun () -> Table.find_opt table symbol)

    let remember symbol print =
      let lock, table = shard symbol in
      Mutex.protect lock (fun () -> Table.replace table symbol print);
      print
  end

  module Type_prints = Prints (struct type t = type_constructor end)
  module Constant_prints = Prints (struct type t = constant end)
  module Axiom_prints = Prints (struct type t = axiom end)

  (** The declarations whose fingerprint is being computed, which appear in
      their own defining theorems by name alone.  Only a comprehension type
      and its representation constant mention each other, and they share
      one fingerprint, so every fingerprint is the same however it is
      reached. *)
  type within = { own_types : string list; own_constants : string list }

  let nothing = { own_types = []; own_constants = [] }

  (* Only the signature's own symbol of a name is fingerprinted against the
     signature's definitions. *)
  let own_type signature (symbol : type_constructor symbol) =
    match Names.find_opt symbol.name signature.type_index with
    | Some found when found.stamp = symbol.stamp -> ()
    | _ -> refuse "image" ("type " ^ symbol.name ^ " is not the signature's own")

  let own_constant signature (symbol : constant symbol) =
    match Names.find_opt symbol.name signature.const_index with
    | Some found when found.stamp = symbol.stamp -> ()
    | _ -> refuse "image" ("constant " ^ symbol.name ^ " is not the signature's own")

  let rec type_print signature within memo ty =
    match Type_nodes.find_opt memo ty with
    | Some print -> print
    | None ->
        let print = match ty with
          | Type_variable name -> digest [ "variable"; name ]
          | Type_application (symbol, args, _) ->
              let head =
                if List.mem symbol.name within.own_types then digest [ "own type"; symbol.name ]
                else type_symbol_print signature symbol in
              digest ("type" :: head :: List.map (type_print signature within memo) args) in
        Type_nodes.replace memo ty print;
        print

  and var_print signature within types (v : var) =
    digest [ "variable"; v.var_name; type_print signature within types v.var_ty ]

  and term_print signature within ((types, terms) as memo) tm =
    match Term_nodes.find_opt terms tm with
    | Some print -> print
    | None ->
        Work_budget.step ();
        let print = match tm with
          | Variable v -> var_print signature within types v
          | Constant (symbol, ty) ->
              let head =
                if List.mem symbol.name within.own_constants then digest [ "own constant"; symbol.name ]
                else constant_symbol_print signature symbol in
              digest [ "constant"; head; type_print signature within types ty ]
          | Application (f, x, _) ->
              digest [ "application"; term_print signature within memo f; term_print signature within memo x ]
          | Abstraction (v, b, _) ->
              digest [ "abstraction"; var_print signature within types v; term_print signature within memo b ] in
        Term_nodes.replace terms tm print;
        print

  and theorem_print signature within th =
    let (Sequent { conclusion = c; grade = g; _ }) = th in
    digest [ term_print signature within (Type_nodes.create 16, Term_nodes.create 64) c; world_field g ]

  (* A comprehension type and its representation constant have one
     fingerprint between them. *)
  and definition_group signature type_name (rep_name, injective, range) =
    let arity, support = get_type_info "image" signature type_name in
    let within = { own_types = [ type_name ]; own_constants = [ rep_name ] } in
    digest [ "type definition"; type_name; string_of_int arity; world_field support; rep_name;
             theorem_print signature within injective; theorem_print signature within range ]

  and type_symbol_print signature symbol =
    match Type_prints.remembered symbol with
    | Some print -> print
    | None ->
        own_type signature symbol;
        let print = match Names.find_opt symbol.name signature.type_definitions with
          | Some definition -> digest [ "defined type"; definition_group signature symbol.name definition ]
          | None ->
              let arity, support = get_type_info "image" signature symbol.name in
              digest [ "primitive type"; symbol.name; string_of_int arity; world_field support ] in
        Type_prints.remember symbol print

  and constant_symbol_print signature symbol =
    match Constant_prints.remembered symbol with
    | Some print -> print
    | None ->
        own_constant signature symbol;
        let generic, support = const_info symbol in
        let generic_print () = type_print signature nothing (Type_nodes.create 8) generic in
        let print = match Names.find_opt symbol.name signature.definitions with
          | Some definition ->
              digest [ "defined constant"; symbol.name; generic_print (); world_field support;
                       theorem_print signature { nothing with own_constants = [ symbol.name ] } definition ]
          | None ->
              (* A representation constant has the type [τ → host] of its
                 comprehension type [τ]. *)
              let representation = match generic with
                | Type_application (f, [ Type_application (defined, _, _); _ ], _) when f == fun_symbol -> (
                    match Names.find_opt defined.name signature.type_definitions with
                    | Some ((rep_name, _, _) as definition) when String.equal rep_name symbol.name ->
                        Some (definition_group signature defined.name definition)
                    | _ -> None)
                | Type_variable _ | Type_application _ -> None in
              match representation with
              | Some group -> digest [ "representation"; symbol.name; group ]
              | None -> digest [ "primitive constant"; symbol.name; generic_print (); world_field support ] in
        Constant_prints.remember symbol print

  let axiom_print signature name =
    match Names.find_opt name signature.axioms with
    | None -> refuse "image" ("axiom " ^ name ^ " is not declared")
    | Some (symbol, th) -> (
        match Axiom_prints.remembered symbol with
        | Some print -> print
        | None -> Axiom_prints.remember symbol (digest [ "axiom"; name; theorem_print signature nothing th ]))

  (* {3 The byte format}

     A magic line, the format, then five tables: strings, declarations with
     their fingerprints, types, terms and theorems.  Integers are unsigned
     LEB128.  An entry refers only to entries of earlier tables or before it
     in its own, so decoding is one pass over the input that checks every
     reference against what has been read.  Building a type or term from
     the decoded tables then recurses through its references, as deep as
     the recorded term is nested. *)

  let magic = "GRADED-KERNEL-IMAGE\n"

  let add_int buffer n =
    if n < 0 then invalid_arg "image: negative integer";
    let rec go n =
      if n < 0x80 then Buffer.add_char buffer (Char.unsafe_chr n)
      else (Buffer.add_char buffer (Char.unsafe_chr (n land 0x7f lor 0x80)); go (n lsr 7)) in
    go n

  type kind = Type_kind | Constant_kind | Axiom_kind

  (* A recorded declaration: names and the predicate by their indices, a
     constant's support and what its unique existence used, with the
     declaration's fingerprint. *)
  type declared =
    | Constant_declared of int * int * World.t * int array * string
    | Type_declared of int * int * int list * int * string

  let kind_code = function Type_kind -> 0 | Constant_kind -> 1 | Axiom_kind -> 2

  type writer = {
    signature : signature;
    strings : (string, int) Hashtbl.t;
    string_table : Buffer.t;
    mutable string_count : int;
    declarations : (int * string, int) Hashtbl.t;
    declaration_table : Buffer.t;
    mutable declaration_count : int;
    types : int Type_nodes.t;
    type_entries : (string, int) Hashtbl.t;
    type_table : Buffer.t;
    mutable type_count : int;
    terms : int Term_nodes.t;
    variables : int Variable_table.t;
    term_entries : (string, int) Hashtbl.t;
    term_table : Buffer.t;
    mutable term_count : int;
  }

  let string_index writer text =
    match Hashtbl.find_opt writer.strings text with
    | Some index -> index
    | None ->
        let index = writer.string_count in
        add_int writer.string_table (String.length text);
        Buffer.add_string writer.string_table text;
        Hashtbl.add writer.strings text index;
        writer.string_count <- index + 1;
        index

  let declaration_index writer kind name =
    match Hashtbl.find_opt writer.declarations (kind_code kind, name) with
    | Some index -> index
    | None ->
        let signature = writer.signature in
        let print = match kind with
          | Type_kind -> type_symbol_print signature (get_type_decl "image" signature name)
          | Constant_kind -> constant_symbol_print signature (get_const_decl "image" signature name)
          | Axiom_kind -> axiom_print signature name in
        let index = writer.declaration_count in
        let name_index = string_index writer name in
        add_int writer.declaration_table (kind_code kind);
        add_int writer.declaration_table name_index;
        Buffer.add_string writer.declaration_table print;
        Hashtbl.add writer.declarations (kind_code kind, name) index;
        writer.declaration_count <- index + 1;
        index

  let rec write_type writer ty =
    match Type_nodes.find_opt writer.types ty with
    | Some index -> index
    | None ->
        let entry = Buffer.create 16 in
        (match ty with
         | Type_variable name -> add_int entry 0; add_int entry (string_index writer name)
         | Type_application (symbol, args, _) ->
             let args = List.map (write_type writer) args in
             add_int entry 1; add_int entry (declaration_index writer Type_kind symbol.name);
             add_int entry (List.length args); List.iter (add_int entry) args);
        let entry = Buffer.contents entry in
        let index = match Hashtbl.find_opt writer.type_entries entry with
          | Some index -> index
          | None ->
              let index = writer.type_count in
              Buffer.add_string writer.type_table entry;
              Hashtbl.add writer.type_entries entry index;
              writer.type_count <- index + 1;
              index in
        Type_nodes.add writer.types ty index;
        index

  (* A node is recorded once for each structure, whatever nodes hold it:
     its entry names its parts by their indices, so equal entries are equal
     nodes. The tables are thus the same however the encoded terms happen
     to share their nodes, as interning, and so the order in which other
     theories were checked, decides; the physical tables only spare
     encoding a node twice. *)
  let known_term writer tm =
    match tm with
    | Variable v -> Variable_table.find_opt writer.variables v
    | Constant _ -> None
    | Application _ | Abstraction _ -> Term_nodes.find_opt writer.terms tm

  (* A constant is not remembered by node: copies of one made apart, which
     a leaf's structural hash would put in one bucket, are each written
     again, in constant time, and found by their entry. *)
  let remember_term writer tm index =
    match tm with
    | Variable v -> Variable_table.add writer.variables v index
    | Constant _ -> ()
    | Application _ | Abstraction _ -> Term_nodes.add writer.terms tm index

  (* Each node written is charged once, so that a deadline or cancellation
     observed around the encoding stops it. *)
  let rec write_term writer tm =
    match known_term writer tm with
    | Some index -> index
    | None ->
        Work_budget.step ();
        let entry = Buffer.create 16 in
        (match tm with
         | Variable v ->
             let ty = write_type writer v.var_ty in
             add_int entry 0; add_int entry (string_index writer v.var_name); add_int entry ty
         | Constant (symbol, ty) ->
             let ty = write_type writer ty in
             add_int entry 1; add_int entry (declaration_index writer Constant_kind symbol.name); add_int entry ty
         | Application (f, x, _) ->
             let f = write_term writer f in
             let x = write_term writer x in
             add_int entry 2; add_int entry f; add_int entry x
         | Abstraction (v, b, _) ->
             let v = write_term writer (Variable v) in
             let b = write_term writer b in
             add_int entry 3; add_int entry v; add_int entry b);
        let entry = Buffer.contents entry in
        let index = match Hashtbl.find_opt writer.term_entries entry with
          | Some index -> index
          | None ->
              let index = writer.term_count in
              Buffer.add_string writer.term_table entry;
              Hashtbl.add writer.term_entries entry index;
              writer.term_count <- index + 1;
              index in
        remember_term writer tm index;
        index

  (* The declarations a statement mentions, each compound node visited once
     and charged once; a leaf is visited at each occurrence, in constant
     time, rather than remembered by its structural hash. *)
  let mentioned writer terms =
    let used = Hashtbl.create 32 and types = Type_nodes.create 32 and seen = Term_nodes.create 64 in
    let use kind name = Hashtbl.replace used (declaration_index writer kind name) () in
    let rec visit_type ty =
      if not (Type_nodes.mem types ty) then (
        Type_nodes.add types ty ();
        match ty with
        | Type_variable _ -> ()
        | Type_application (symbol, args, _) -> use Type_kind symbol.name; List.iter visit_type args) in
    let rec visit tm =
      match tm with
      | Variable v -> visit_type v.var_ty
      | Constant (symbol, ty) -> use Constant_kind symbol.name; visit_type ty
      | Application _ | Abstraction _ when Term_nodes.mem seen tm -> ()
      | Application (f, x, _) -> Work_budget.step (); Term_nodes.add seen tm (); visit f; visit x
      | Abstraction (v, x, _) -> Work_budget.step (); Term_nodes.add seen tm (); visit_type v.var_ty; visit x in
    List.iter visit terms;
    used

  (* The declarations [signature] makes beyond [origin], as each was made:
     a constant by its defining property, the predicate [λx. P x] of which
     its defining theorem [P c] is the instance, at the support it was
     declared with; a comprehension type by its parameters and predicate.
     A representation constant comes with its type.  Creation order is
     stamp order, so each mentions only what is declared before it. *)
  let declared_beyond ~origin signature =
    let types, constants = Signature.declared_since ~origin signature in
    let representations = List.filter_map (fun name ->
        Option.map (fun (rep_name, _, _) -> rep_name) (Names.find_opt name signature.type_definitions)) types in
    let types = List.map (fun name ->
        let symbol = get_type_decl "image" signature name in
        match Names.find_opt name signature.type_definitions with
        | None -> refuse "image" ("type " ^ name ^ " has no definition to record")
        | Some definition -> symbol.stamp, `Type (symbol, definition)) types in
    let constants = List.filter_map (fun name ->
        if List.mem name representations then None else
        let symbol = get_const_decl "image" signature name in
        match Names.find_opt name signature.definitions with
        | None -> refuse "image" ("constant " ^ name ^ " has no definition to record")
        | Some definition -> Some (symbol.stamp, `Constant (symbol, definition))) constants in
    List.map snd (List.sort (fun (left, _) (right, _) -> Int.compare left right) (types @ constants))

  (* [λv. P v] from the defining theorem [P c] of [symbol]. *)
  let defining_predicate (symbol : constant symbol) definition =
    let generic, _ = const_info symbol in
    let (Sequent { conclusion = body; _ }) = definition in
    let names = Hashtbl.create 16 in
    let seen = Term_nodes.create 64 in
    let rec collect = function
      | [] -> ()
      | tm :: rest when Term_nodes.mem seen tm -> collect rest
      | tm :: rest ->
          Work_budget.step ();
          Term_nodes.add seen tm ();
          match tm with
          | Variable v -> Hashtbl.replace names v.var_name (); collect rest
          | Constant _ -> collect rest
          | Application (f, x, _) -> collect (f :: x :: rest)
          | Abstraction (v, x, _) -> Hashtbl.replace names v.var_name (); collect (x :: rest) in
    collect [body];
    let rec fresh name = if Hashtbl.mem names name then fresh (name ^ "'") else name in
    let v = make_variable (fresh "c", generic) in
    let memo = Term_nodes.create 64 in
    let rec replace tm =
      match Term_nodes.find_opt memo tm with
      | Some replaced -> replaced
      | None ->
          let replaced = match tm with
            | Constant (s, ty) when s == symbol ->
                if not (type_equal ty generic) then refuse "image" ("constant " ^ symbol.name ^ " occurs in its definition at another type");
                v
            | Constant _ | Variable _ -> tm
            | Application (f, x, _) ->
                let f' = replace f and x' = replace x in
                if f' == f && x' == x then tm else make_application (f', x')
            | Abstraction (b, t, _) ->
                let t' = replace t in
                if t' == t then tm else abs "image" b t' in
          Term_nodes.add memo tm replaced;
          replaced in
    make_abstraction (v, replace body)

  (* The predicate [p] of a comprehension type, from its range law
     [∀r. p r = (∃s. rep s = r)]. *)
  let comprehension_predicate range =
    let (Sequent { conclusion = c; _ }) = range in
    match c with
    | Application (_, Abstraction (_, Application (Application (_, Application (p, _, _), _), _, _), _), _) -> p
    | Variable _ | Constant _ | Application _ | Abstraction _ ->
        refuse "image" "a comprehension type's range law has an unexpected shape"

  (* What a certificate holds beyond the syntax it certifies, and every
     foundational axiom, visible or not. *)
  let beyond_syntax writer certificate syntax =
    let index = function
      | Certificate.Type_name name -> declaration_index writer Type_kind name
      | Constant_name name -> declaration_index writer Constant_kind name
      | Axiom_name name -> declaration_index writer Axiom_kind name in
    List.map index (Certificate.difference certificate syntax)
    @ List.map (fun name -> index (Certificate.Axiom_name name)) (Certificate.axiom_dependencies certificate)

  let encode ?origin ?(types = []) ?(terms = []) signature theorems =
    let writer = {
      signature;
      strings = Hashtbl.create 256; string_table = Buffer.create 4096; string_count = 0;
      declarations = Hashtbl.create 256; declaration_table = Buffer.create 4096; declaration_count = 0;
      types = Type_nodes.create 256; type_entries = Hashtbl.create 256; type_table = Buffer.create 4096; type_count = 0;
      terms = Term_nodes.create 1024; variables = Variable_table.create 256; term_entries = Hashtbl.create 1024;
      term_table = Buffer.create 16384; term_count = 0 } in
    let theorem_table = Buffer.create 4096 in
    List.iter (fun (Sequent { certificate; _ } as th) ->
        if not (admits_certificate signature certificate) then
          refuse "image" "a theorem uses declarations outside the signature";
        let (Sequent { hypotheses = hyps; conclusion = c; grade = g; _ }) = th in
        let context = context th in
        let statement = c :: hyps @ context in
        let used = mentioned writer statement in
        let syntax = List.fold_left (fun acc tm -> union_certificate "image" acc (term_certificate "image" tm))
            Certificate.empty statement in
        List.iter (fun index -> Hashtbl.replace used index ()) (beyond_syntax writer certificate syntax);
        let list items = add_int theorem_table (List.length items); List.iter (add_int theorem_table) items in
        list (List.map (write_term writer) context);
        list (List.map (write_term writer) hyps);
        add_int theorem_table (write_term writer c);
        add_int theorem_table (World.index g);
        list (List.sort Int.compare (Hashtbl.fold (fun index () acc -> index :: acc) used [])))
      theorems;
    (* Types and terms recorded as roots of their own, carrying no authority. *)
    let type_roots = List.map (fun ty ->
        if not (admits_certificate signature (type_certificate ty)) then
          refuse "image" "a type uses declarations outside the signature";
        write_type writer ty) types in
    let term_roots = List.map (fun tm ->
        if not (admits_certificate signature (term_certificate "image" tm)) then
          refuse "image" "a term uses declarations outside the signature";
        write_term writer tm) terms in
    (* The declarations themselves, each written over the ones before it. *)
    let declared = match origin with
      | None -> []
      | Some origin -> List.map (function
          | `Constant ((symbol : constant symbol), definition) ->
              let defining = defining_predicate symbol definition in
              let predicate = write_term writer defining in
              (* The symbol's certificate holds the unique existence's, and the symbol itself. *)
              let syntax = union_certificate "image" (term_certificate "image" defining)
                  (Certificate.singleton (Certificate.Constant_name symbol.name) symbol.stamp) in
              let uses = beyond_syntax writer symbol.certificate syntax in
              Constant_declared (string_index writer symbol.name, predicate, snd (const_info symbol),
                                 Array.of_list (List.sort_uniq Int.compare uses),
                                 constant_symbol_print signature symbol)
          | `Type ((symbol : type_constructor symbol), ((rep_name, _, range) as _definition)) ->
              let representation = get_const_decl "image" signature rep_name in
              let parameters = match fst (const_info representation) with
                | Type_application (f, [ Type_application (defined, parameters, _); _ ], _)
                  when f == fun_symbol && defined == symbol -> parameters
                | Type_variable _ | Type_application _ ->
                    refuse "image" ("type " ^ symbol.name ^ " has a representation of an unexpected type") in
              let predicate = write_term writer (comprehension_predicate range) in
              Type_declared (string_index writer symbol.name, string_index writer rep_name,
                             List.map (write_type writer) parameters, predicate, type_symbol_print signature symbol))
          (declared_beyond ~origin signature) in
    let output = Buffer.create (Buffer.length writer.term_table + 16384) in
    Buffer.add_string output magic;
    add_int output format;
    let table count contents = add_int output count; Buffer.add_buffer output contents in
    table writer.string_count writer.string_table;
    table writer.declaration_count writer.declaration_table;
    table writer.type_count writer.type_table;
    table writer.term_count writer.term_table;
    table (List.length theorems) theorem_table;
    let roots indices = add_int output (List.length indices); List.iter (add_int output) indices in
    roots type_roots;
    roots term_roots;
    add_int output (List.length declared);
    List.iter (function
        | Constant_declared (name, predicate, support, uses, print) ->
            add_int output 0; add_int output name; add_int output predicate; add_int output (World.index support);
            add_int output (Array.length uses); Array.iter (add_int output) uses;
            Buffer.add_string output print
        | Type_declared (name, rep_name, parameters, predicate, print) ->
            add_int output 1; add_int output name; add_int output rep_name;
            add_int output (List.length parameters); List.iter (add_int output) parameters;
            add_int output predicate; Buffer.add_string output print) declared;
    Buffer.contents output

  (* {3 Reading} *)

  type declaration = { kind : kind; name : string; print : string }

  type type_entry = Type_variable_entry of string | Type_application_entry of int * int array

  type term_entry =
    | Variable_entry of string * int
    | Constant_entry of int * int
    | Application_entry of int * int
    | Abstraction_entry of int * int

  type theorem_entry = { context : int array; hyps : int array; c : int; grade : World.t; uses : int array }

  type t = {
    declarations : declaration array;
    type_entries : type_entry array;
    term_entries : term_entry array;
    theorem_entries : theorem_entry array;
    strings : string array;
    type_roots : int array;
    term_roots : int array;
    declared : declared array;
    lock : Mutex.t;
    (* What was built over the last receiving signature, valid in any
       signature containing that one's certificate, and the stamp each
       recorded declaration last matched its fingerprint at. *)
    mutable built_for : certificate;
    built_types : simple_type option array;
    built_terms : term option array;
    verified : int array;
  }

  let size image = Array.length image.theorem_entries

  let decode bytes =
    let length = String.length bytes and position = ref 0 in
    let fail what = refuse "image" ("malformed " ^ what) in
    let byte () =
      if !position >= length then fail "input: it ends early";
      let value = Char.code bytes.[!position] in
      incr position; value in
    let int () =
      let rec go shift acc =
        if shift > 56 then fail "integer";
        let value = byte () in
        let acc = acc lor ((value land 0x7f) lsl shift) in
        (* The ninth byte reaches the sign bit, which no written integer sets. *)
        if acc < 0 then fail "integer"
        else if value land 0x80 = 0 then acc else go (shift + 7) acc in
      go 0 0 in
    (* Every entry takes at least one byte, so no count exceeds what is left. *)
    let count () = let n = int () in if n > length - !position then fail "count" else n in
    let index bound what = let i = int () in if i >= bound then fail what else i in
    let raw n =
      if n > length - !position then fail "input: it ends early";
      let text = String.sub bytes !position n in
      position := !position + n; text in
    let header = String.length magic in
    if length < header || not (String.equal (String.sub bytes 0 header) magic) then refuse "image" "not a kernel image";
    position := header;
    if int () <> format then refuse "image" "unsupported kernel image format";
    let strings = Array.init (count ()) (fun _ -> raw (count ())) in
    let string () = strings.(index (Array.length strings) "string reference") in
    let declarations = Array.init (count ()) (fun _ ->
        let kind = match int () with 0 -> Type_kind | 1 -> Constant_kind | 2 -> Axiom_kind | _ -> fail "declaration" in
        let name = string () in
        { kind; name; print = raw Digest.BLAKE256.hash_length }) in
    let declaration kind what =
      let i = index (Array.length declarations) what in
      if declarations.(i).kind <> kind then fail what else i in
    let type_count = count () in
    let type_entries = Array.make type_count (Type_variable_entry "") in
    for i = 0 to type_count - 1 do
      type_entries.(i) <- (match int () with
          | 0 -> Type_variable_entry (string ())
          | 1 ->
              let symbol = declaration Type_kind "type constructor reference" in
              Type_application_entry (symbol, Array.init (count ()) (fun _ -> index i "type reference"))
          | _ -> fail "type")
    done;
    let term_count = count () in
    let term_entries = Array.make term_count (Variable_entry ("", 0)) in
    for i = 0 to term_count - 1 do
      term_entries.(i) <- (match int () with
          | 0 -> let name = string () in Variable_entry (name, index type_count "type reference")
          | 1 ->
              let symbol = declaration Constant_kind "constant reference" in
              Constant_entry (symbol, index type_count "type reference")
          | 2 -> let f = index i "term reference" in Application_entry (f, index i "term reference")
          | 3 -> let v = index i "term reference" in Abstraction_entry (v, index i "term reference")
          | _ -> fail "term")
    done;
    let theorem_entries = Array.init (count ()) (fun _ ->
        let terms () = Array.init (count ()) (fun _ -> index term_count "term reference") in
        let context = terms () in
        let hyps = terms () in
        let c = index term_count "term reference" in
        let grade = world_of_code (int ()) in
        let uses = Array.init (count ()) (fun _ -> index (Array.length declarations) "declaration reference") in
        { context; hyps; c; grade; uses }) in
    let type_roots = Array.init (count ()) (fun _ -> index type_count "type root") in
    let term_roots = Array.init (count ()) (fun _ -> index term_count "term root") in
    let string_reference () = index (Array.length strings) "string reference" in
    let declared = Array.init (count ()) (fun _ ->
        match int () with
        | 0 ->
            let name = string_reference () in
            let predicate = index term_count "term reference" in
            let support = world_of_code (int ()) in
            let uses = Array.init (count ()) (fun _ -> index (Array.length declarations) "declaration reference") in
            Constant_declared (name, predicate, support, uses, raw Digest.BLAKE256.hash_length)
        | 1 ->
            let name = string_reference () in
            let rep_name = string_reference () in
            let parameters = List.init (count ()) (fun _ -> index type_count "type reference") in
            let predicate = index term_count "term reference" in
            Type_declared (name, rep_name, parameters, predicate, raw Digest.BLAKE256.hash_length)
        | _ -> fail "declaration") in
    if !position <> length then fail "input: bytes follow the declarations";
    { declarations; type_entries; term_entries; theorem_entries; type_roots; term_roots; declared;
      strings; lock = Mutex.create ();
      built_for = Certificate.empty;
      built_types = Array.make type_count None; built_terms = Array.make term_count None;
      verified = Array.make (Array.length declarations) 0 }

  (* The receiving declaration of a recorded one, once its fingerprint
     matches: its certificate, and its support or, for an axiom, the grade of
     its schema. *)
  let receive signature image index =
    let { kind; name; print } = image.declarations.(index) in
    let stamp, certificate, support, actual = match kind with
      | Type_kind ->
          let symbol = get_type_decl "image" signature name in
          symbol.stamp, symbol.certificate, declared_type_support symbol, (fun () -> type_symbol_print signature symbol)
      | Constant_kind ->
          let symbol = get_const_decl "image" signature name in
          symbol.stamp, symbol.certificate, snd (const_info symbol), (fun () -> constant_symbol_print signature symbol)
      | Axiom_kind -> (
          match Names.find_opt name signature.axioms with
          | None -> refuse "image" ("axiom " ^ name ^ " is not declared")
          | Some (symbol, th) -> symbol.stamp, symbol.certificate, grade th, (fun () -> axiom_print signature name)) in
    if image.verified.(index) <> stamp then (
      if not (String.equal (actual ()) print) then
        refuse "image" (Certificate.describe (match kind with
            | Type_kind -> Certificate.Type_name name
            | Constant_kind -> Constant_name name
            | Axiom_kind -> Axiom_name name) ^ " no longer means what it meant");
      image.verified.(index) <- stamp);
    certificate, support

  (* The certificates of recorded declarations, joined, and their supports. *)
  let received signature image uses =
    Array.fold_left (fun (dependencies, support) use ->
        let certificate, declared = receive signature image use in
        union_certificate "image" dependencies certificate, World.join support declared)
      (Certificate.empty, World.intuitionistic) uses

  let rec build_type signature image index =
    match image.built_types.(index) with
    | Some ty -> ty
    | None ->
        let ty = match image.type_entries.(index) with
          | Type_variable_entry name -> Type_variable name
          | Type_application_entry (symbol, args) ->
              ignore (receive signature image symbol);
              let args = Array.to_list (Array.map (build_type signature image) args) in
              type_application "image" (applied_type_decl "image" signature image.declarations.(symbol).name (List.length args)) args in
        let ty = Interned.type_ ty in
        image.built_types.(index) <- Some ty;
        ty

  (* Every image records its own types and terms, so the theories installed
     from images would each hold their own copy of what their statements
     share, as [x ≤ y] at one type: each node built is interned
     ({!Interned}), once its parts are, so theorems from different images,
     and theorems checked from source and shared, share their common
     subterms. *)
  let rec build_term signature image index =
    match image.built_terms.(index) with
    | Some tm -> tm
    | None ->
        let tm = match image.term_entries.(index) with
          | Variable_entry (name, ty) -> Variable (make_var name (build_type signature image ty))
          | Constant_entry (symbol, ty) ->
              ignore (receive signature image symbol);
              make_constant_at_type signature (image.declarations.(symbol).name, build_type signature image ty)
          | Application_entry (f, x) -> make_application (build_term signature image f, build_term signature image x)
          | Abstraction_entry (v, b) -> make_abstraction (build_term signature image v, build_term signature image b) in
        let tm = Interned.term tm in
        image.built_terms.(index) <- Some tm;
        tm

  (* What was built over a signature this one does not contain may use
     declarations it lacks. *)
  let rebase signature image =
    if not (admits_certificate signature image.built_for) then (
      Array.fill image.built_types 0 (Array.length image.built_types) None;
      Array.fill image.built_terms 0 (Array.length image.built_terms) None);
    image.built_for <- signature.certificate

  let types image = Array.length image.type_roots
  let terms image = Array.length image.term_roots

  let type_ signature image index =
    if disabled () then refuse "image" "theory images are disabled in this process";
    if index < 0 || index >= types image then invalid_arg "image: no such type";
    Mutex.protect image.lock (fun () ->
        rebase signature image;
        build_type signature image image.type_roots.(index))

  let term signature image index =
    if disabled () then refuse "image" "theory images are disabled in this process";
    if index < 0 || index >= terms image then invalid_arg "image: no such term";
    Mutex.protect image.lock (fun () ->
        rebase signature image;
        build_term signature image image.term_roots.(index))

  let declarations image = Array.length image.declared

  let stages Authority signature image =
    if disabled () then refuse "image" "theory images are disabled in this process";
    let rule = "image" in
    let same name print actual =
      if not (String.equal print actual) then
        refuse "image" ("the replayed declaration of " ^ name ^ " does not have its recorded fingerprint") in
    Mutex.protect image.lock (fun () ->
        let stages = Array.make (Array.length image.declared + 1) signature in
        ignore (Array.fold_left (fun (index, signature) declared ->
            rebase signature image;
            let signature = match declared with
            | Constant_declared (name, predicate, support, uses, print) ->
                let name = image.strings.(name) in
                let built = build_term signature image predicate in
                let v, body = match built with
                  | Abstraction (v, body, _) -> v, body
                  | Variable _ | Constant _ | Application _ ->
                      refuse "image" ("the recorded predicate of " ^ name ^ " is not an abstraction") in
                (* As {!theorem} admits only propositions over the theorem's
                   context: [binder] does not check its body's type, and the
                   witness below has no context, so the unique existence must
                   be a closed proposition. *)
                if not (type_equal (type_of body) prop_type) then
                  refuse "image" ("the recorded predicate of " ^ name ^ " is not a predicate");
                let unique = binder rule signature "?!" v body in
                if not (Variables.is_empty (free_variable_set unique)) then
                  refuse "image" ("the recorded predicate of " ^ name ^ " has free variables");
                let dependencies, used = received signature image uses in
                if not (World.leq (World.join (term_support unique) used) support) then
                  refuse "image" ("the recorded support of " ^ name ^ " lies below what it depends on");
                (* A constant {!new_basic_definition} made from [c = r] is
                   recorded with the predicate [λc. c = r] and, as uses, only
                   the axioms [r] depends on.  It is made again the same way,
                   admitting nothing, so that its certificate is [r]'s and its
                   own, as the original's was; it must then depend on exactly
                   the recorded uses.  Made from the unique existence instead,
                   it would also hold [?!] and every declaration the
                   definition of [?!] uses, so that a theorem over it would
                   have another certificate than when checked from source. *)
                let axiomatic use = match image.declarations.(use).kind with
                  | Axiom_kind -> true
                  | Type_kind | Constant_kind -> false in
                let defining = match body with
                  | Application (Application (Constant (equality, _), Variable bound, _), r, _)
                    when is_eq_symbol equality && var_equal bound v && Variables.is_empty (free_variable_set r)
                         && Array.for_all axiomatic uses -> Some r
                  | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
                let signature = match defining with
                  | Some r ->
                      let signature, _ = new_basic_definition signature (make_equation rule (Variable (make_var name v.var_ty)) r) in
                      let symbol = get_const_decl rule signature name in
                      let syntax = union_certificate rule (term_certificate rule built)
                          (Certificate.singleton (Certificate.Constant_name name) symbol.stamp) in
                      let named = function
                        | Certificate.Type_name name -> Type_kind, name
                        | Constant_name name -> Constant_kind, name
                        | Axiom_name name -> Axiom_kind, name in
                      let depends = List.map named (Certificate.difference symbol.certificate syntax)
                                    @ List.map (fun name -> Axiom_kind, name) (Certificate.axiom_dependencies symbol.certificate) in
                      let recorded = Array.to_list (Array.map (fun use -> let { kind; name; _ } = image.declarations.(use) in kind, name) uses) in
                      let order (left_kind, left) (right_kind, right) =
                        match Int.compare (kind_code left_kind) (kind_code right_kind) with
                        | 0 -> String.compare left right
                        | order -> order in
                      if not (List.equal (fun left right -> order left right = 0)
                                (List.sort_uniq order depends) (List.sort_uniq order recorded)) then
                        refuse "image" ("the replayed definition of " ^ name ^ " does not depend on its recorded uses");
                      signature
                  | None ->
                      (* The unique existence the declaration was made from, which
                         the image is trusted to record, depending on what it used. *)
                      let witness = sequent rule ~dependencies
                        ~context:Variables.empty
                        ~hypotheses:[]
                        ~grade:support
                        unique in
                      Atomic.incr minted;
                      fst (new_specification signature name witness) in
                same name print (constant_symbol_print signature (get_const_decl rule signature name));
                signature
            | Type_declared (name, rep_name, parameters, predicate, print) ->
                let type_name = image.strings.(name) and rep_name = image.strings.(rep_name) in
                let parameters = List.map (build_type signature image) parameters in
                let p = build_term signature image predicate in
                let signature, _ = new_basic_type_definition signature ~type_name ~rep_name ~parameters p in
                same type_name print (type_symbol_print signature (get_type_decl rule signature type_name));
                signature in
            stages.(index + 1) <- signature;
            index + 1, signature)
          (0, signature) image.declared);
        stages)

  let declare authority signature image =
    let stages = stages authority signature image in
    stages.(Array.length stages - 1)

  let theorem Authority signature image index =
    if disabled () then refuse "image" "theory images are disabled in this process";
    if index < 0 || index >= size image then invalid_arg "image: no such theorem";
    Mutex.protect image.lock (fun () ->
        rebase signature image;
        let { context; hyps; c; grade; uses } = image.theorem_entries.(index) in
        let dependencies, support = received signature image uses in
        let term index = build_term signature image index in
        let ctx = mk_ctx "image" (Array.to_list (Array.map term context)) in
        let proposition what tm =
          if not (type_equal (type_of tm) prop_type) then refuse "image" ("a " ^ what ^ " is not a proposition");
          if not (covers ctx tm) then refuse "image" ("a " ^ what ^ " is not over the theorem's context");
          tm in
        let hyps = sort_hypotheses (Array.to_list (Array.map (fun index -> proposition "hypothesis" (term index)) hyps)) in
        let c = proposition "conclusion" (term c) in
        let support = List.fold_left (fun support tm -> World.join support (term_support tm))
            (World.join support (World.join (ctx_support ctx) (term_support c))) hyps in
        if not (World.leq support grade) then refuse "image" "a grade lies below the theorem's support";
        let th = sequent "image" ~dependencies ~introduced:(List.map var_term (Variables.elements ctx) @ hyps)
          ~context:ctx
          ~hypotheses:hyps
          ~grade
          c in
        let (Sequent { certificate; _ }) = th in
        if not (admits_certificate signature certificate) then refuse "image" "a theorem uses foreign declarations";
        Atomic.incr minted;
        th)
end
