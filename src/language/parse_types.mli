(** What reading reports beside a term or type: the occurrences it resolved,
    the members of a declaration, and the structure of an instance or an
    [obtains]. *)

open Kernel

type inferred_type = {
  ty : Kernel.simple_type;  (** The completed inferred type. *)
  flexible : Kernel.simple_type list;
      (** The type variables left open by inference, excluding written
          variables and the types of fixed parameters. *)
}
(** Read-only type information for diagnostic compatibility checks. *)

type occurrence_kind = Variable of {implicit : bool; resembles : string option; inferred : inferred_type option}
  (** A variable. [implicit] holds of a free one that nothing binds
      explicitly, neither a binder, a fixed parameter nor a pattern, so that
      only the statement's quantifying it binds it. A free one written as an
      unqualified name of at least three letters that is a near miss of a
      constant in scope, as [lenght] is of [length], carries that constant's
      spelling in [resembles], since it is more likely a misspelling than a
      deliberate variable. [inferred] records an implicit variable's completed
      type after all declaration clauses have constrained it. *)
  | Constant of string | Type_constructor of string
  | Type_alias of string * simple_type list option
  (** An alias and its actual arguments. Arguments are unavailable while a
      recursive datatype they mention has not yet been published. *)
  | Type_variable of string option
  (** A type variable; one written as an unqualified Latin name of at least
      three letters that is a near miss of a type in scope, as [lsit] is of
      [list], carries that type's spelling, since it is more likely a
      misspelling than a deliberate variable. *)
  | Notation of string  (** A literal of the notation declaration named. *)
  | Fact of string
  (** A theory fact cited by name in a proof or fact expression; facts local
      to a proof are not recorded. *)
  | Application of string * written
  (** An application, at its whole text, of a constant the source names
      where a term notation in scope is headed by that constant, so that a
      display might write it with the notation: one for each application
      in its spine, of the reading chosen. A checker of commands reads these
      and keeps none with what it checked. *)
  | Lambda of written
  (** A function written [λx. body] with one binder, at its text, within the
      parentheses it is written in, if any, whose body is headed by a
      constant that heads a term notation in scope, so that a display might
      write it as an operator section: [(· ∈ T)] for [λx. x ∈ T]. The
      binder is written alone, without a type, and the function writes no
      term abbreviation, which a display would write out. A checker of
      commands reads these and keeps none with what it checked. *)
  | Notated of Mixfix.t * written
  (** A term written with the term notation given, at its text, of the
      reading chosen, where another term notation in scope is headed by the
      same constant and writes more of its constants
      ({!Mixfix.template_constants}), so that a display might write more of
      the term with it: [a ≠ b] for [¬(a = b)]. A checker of commands reads
      these and keeps none with what it checked. *)
  | Qualified of string * qualified
  (** A constant or a theory fact, named, written with a qualified name, at
      the name's text, so that a shorter spelling the scope resolves to the
      same constant or fact might write it: [pair] for
      [Sets.ZFC.Pairs.pair] where the namespace is open. A checker of
      commands reads these and keeps none with what it checked. *)
  | Parentheses of (delimited:(removed:Source.range list -> bool) -> budget:int -> Parentheses.redundant list * int)
  (** A fragment, at its text, of the reading chosen, written with grouping
      parentheses: given how many readings it may spend, those of them that
      it reads the same without ({!Parentheses.find}), found only when
      asked for, and how many readings that spent. [delimited] says whether
      the syntax that handed the fragment's text over, such as a proof's,
      which ends a step's fragment at the next step, still reads that text
      as it did with the parentheses [removed]; the reading's own syntax
      decides the rest. A checker of commands reads these and keeps none
      with what it checked. *)

and qualified =
  | Constant_name of written
      (** A constant, as the term it is read as in its place. *)
  | Fact_name of (unit -> string option)
      (** A fact cited by a proof, in a method's arguments or a fact
          expression, which {!Fact} also records: asked, the shortest
          spelling, shorter than the name as written, that the citation
          resolves to the same fact at the same grade, and that names no
          fact local to the proof there, which would take its place; [None]
          where no spelling is. *)

and written = {
  elaborated : term option Lazy.t;
      (** The term as elaborated, converted only when asked for,
          with the dictionaries the reading settled; [None] where it
          settled none for one of them. *)
  displayed : (term * (string * string) list) option Lazy.t;
      (** That term with a variable in place of each abbreviation the source
          wrote in it, and the spelling of each such variable, [?x] or
          [...]: what to display so as to keep the abbreviations, whose
          values the term as elaborated holds. *)
  place : Source.range;
      (** The term's own text, within the parentheses it is
          written in, if any: what writing it otherwise replaces. *)
  rewritten : string -> term list;
      (** What the reading makes of other text written at [place]: the
          source the term was read from is read again whole, with
          the text in its place and everything else as written, in the
          same scope and syntax, and this is the term elaborated there,
          once for each time the reading elaborates it, with the
          dictionaries it settled. A type the reading leaves open there is
          named apart from the type variables of the term, of the variables
          in scope and of the context, so that text leaving open a type the
          source fixed, as a binder written without its ascription may, is
          never the same term. Empty where the source so rewritten
          does not read, ambiguously or otherwise, or settles no
          dictionary for one of those terms, and for a term read
          by a reader that cannot read its source again. *)
  syntax : Syntax_context.t;
  namespace : Namespace.t;  (** Where the term was read. *)
}

type occurrence = { range : Source.range; kind : occurrence_kind }
(** Resolved source occurrences from the selected elaboration. Variables are
    distinguished from constants even when their spellings coincide. *)

type member = { entity : Documentation.entity; range : Source.range; documentation : Documentation.block option; pragmas : Pragma.t list }
(** A member of a declaration, a constructor, field, method or law (a
    constant, or a law's fact), with its written name range and the
    documentation and pragmas written before it. *)

type obtained_group = { range : Source.range; annotation : Source.range option; separator : Source.range option }
(** One witness parameter group, its optional annotation and its preceding [and]. *)

type obtained_fact = { range : Source.range; separator : Source.range option }
(** One witness condition and its preceding [and]. *)

type obtained_case = { groups : obtained_group list; facts : obtained_fact list }
(** Source ranges of one notation-resolved theorem witness alternative. *)

type instance_operation = { operation : Ident.t; ty : Kernel.simple_type; superclass : bool }
(** One required class operation, specialised to the instance carrier. *)

type instance_header = {
  instance_name : Ident.t;
  instance_class : Ident.t;
  instance_head : Kernel.simple_type;
  instance_context : Kernel.term list;
  instance_operations : instance_operation list;
}
(** A header declares nothing; its context supplies the implicit dictionary
    parameters of every local definition. *)
