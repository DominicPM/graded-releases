(** Reading a lemma statement and the attributes, classes and registrations a
    statement can carry. Internal to {!Parser}. *)

open Kernel
open Parse_session

val name : state -> Ident.t
(** Read an identifier. *)

val written_class : session -> state -> Ident.t
(** The class named at the cursor. *)

val member : state -> (string -> Documentation.entity) -> unit
(** A member about to be read claims the pragmas at the cursor, which it
    moves past, and the documentation immediately before them or it, or
    before the separator that introduced it, so both [/// Doc.\n| Cons …]
    and [| /// Doc.\n Cons …] document [Cons]. A pragma is read only
    here, so [#] elsewhere in a declaration is the term's own. Applying
    [member st] captures that position. Supply the entity builder after
    elaboration when the enclosing declaration determines its owner. *)

val members : state -> Parse_types.member list
(** Documentation no member claimed documents nothing. *)

val read_attributes : state -> Attribute.t list
(** Read a bracketed list of distinct theorem attributes. *)

val member_name : state -> Ident.t
(** A package names its facts after the declaration they came from, as
   [twice.def] or [flip.simps]. The lexer only carries a dotted name through
   uppercase components, because a lowercase one is a binder's variable in
   [∀x.P x], so the member components arrive as separate tokens and the
   grammar rejoins them, exactly as a proof script's fact argument does. *)

val read_registration : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?registered:(Ident.t -> Ident.t option) -> Source.range -> Command.t
(** Read a [declare] command. *)

val read_include : session -> ?lexed:lexed -> ?scope:Namespace.t -> Source.range -> Command.t
(** Read an [include] command. *)

val read_class_context : session -> state -> token list -> (Ident.t * string) list
(** A class context, [(eq α, order β) ⇒ …]: the constraints a declaration
    carries ahead of whatever follows, each at the type variable it
    constrains.

    The arrow is the term language's, and no type contains one, so a
    context announces itself: the reader looks ahead for an arrow before
    the signature ends and reads nothing where there is none. A constraint
    is written at a type variable and only at one — a constraint at a type
    that is already built has an instance to answer it, and asking for it
    as a parameter would be asking for a second. *)

val read_sorts : session -> ?scope:Namespace.t -> Source.range -> term list
(** [α : {c} and β : {d}], the class constraints of an interpretation:
    the dictionary variables they become. *)

(** How {!read_lemma} reads a locale header: its [fixes] and [assumes]
    clauses, with no conclusion. An assumption may use names the locale's
    parents provide, which exist only once the parents are interpreted at
    the parameters, so a header with parents is read twice: first for its
    parameters' types, then for its assumptions in the context the parents
    make. *)
type header =
  | Inferring
  (** For the parameters alone, typed as the fixes and the assumptions
      together type them. A name that is neither fixed nor in scope is
      read as a variable, which constrains no parameter's type, as a name
      a parent provides is. The presentation fixes only the parameters,
      and its assumptions, as read here, only say whether there are any. *)
  | Declaring
  (** For the parameters alone, typed by the fixes clause, whose
      assumptions are skipped and left out of the presentation: where the
      assumptions cannot be read before the parents exist, as one naming a
      labelled parent's member cannot. *)
  | Assuming of term list option
  (** The header itself, at the parameters an earlier reading found, if
      given: each fixed name keeps that reading's type. Every name an
      assumption uses must be fixed or in scope; one that is neither is
      refused where it is first written, naming it and its assumption. *)

val read_lemma : session -> ?scope:Namespace.t -> ?fixed:term list -> ?header:header -> Source.range -> Lemma_presentation.t
(** [fixes α : {order} and x : α assumes first: le x y shows le y x].

    [fixes] says what the proof may name. A term variable is written with
    its type after [:], or without one, as in [fixes m n], to take the type
    inference gives it from the whole statement, or from a locale's own
    clauses; what they leave open is generalised, as for a variable of
    [shows] alone. A group without a type ends at [and], [assumes],
    [shows], [obtains] or the end of the text. A type variable is written
    with a sort, and the dictionary the constraint becomes is fixed in its
    place, under the canonical name a sort always introduces. [assumes] names the antecedents, in the order
    they are implied. Both clauses are optional, and a lemma that presents
    only what it shows keeps the goal it has always had. *)
