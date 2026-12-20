(** What a declaration is, as Graded source: the signature a hover, and a
    rendered theory's popup, shows above the declaration's documentation. *)

type part =
  | Text of string  (** Fixed text, such as a keyword. *)
  | Display of string * Graded.Parser.occurrence list
  (** A type or term as the printer displays it, with the occurrences its
      reading back resolves, ranged over the displayed text. *)
  | Grade of Graded.World.t
  (** The grade a statement is proved at, which follows the statement. *)

val constant : Graded.Theory.t -> string -> part list option
(** A constant or term alias by canonical name: its name and type, printed in
    the theory's scope, and for an alias what it expands to; [None] for a
    name the theory does not know. *)

val shown_statement_bytes : int
(** The displayed text a fact's statements may take in its signature: 4096
    bytes. *)

val fact : Graded.Theory.t -> Graded.Theory.fact -> part list
(** Each of a fact's statements with its grade, under the keyword that
    introduced it, such as [theorem], when it was stated by one. Statements
    are shown in turn while their displays fit within
    {!shown_statement_bytes}, the first always; a comment then counts those
    not shown, such as the equations of a case analysis over a datatype of
    hundreds of constructors, each of which names every constructor. *)

val notation : Graded.Theory.t -> string -> part list
(** A notation declaration by canonical name: its source, or else its name,
    described as part of the logic's own syntax only when
    {!Graded.Foundation.logical} says it is, as it does not of notation a
    package generates, such as a datatype's case analysis. *)

val describe : Graded.Theory.t -> Graded.Documentation.entity -> part list option
(** A declaration of any kind; [None] for a constant or fact the theory does
    not know, or a fact whose values cannot be derived. Types, classes and
    other kinds are named with their kind. *)

val text : part list -> string
(** A signature as plain text, as a hover shows it: each grade in brackets,
    such as [  [C]], after its statement. *)

val type_alias : Graded.Theory.t -> string -> part list option
(** A transparent alias and its fully expanded generic definition. *)

val alias_expansion : Graded.Theory.t -> string -> Graded.Kernel.simple_type list ->
  (string * Graded.Parser.occurrence list) option
(** The fully expanded type at this occurrence's actual arguments. *)

val alias_occurrence : Graded.Theory.t -> string -> Graded.Kernel.simple_type list -> part list option
(** The declaration followed by its expansion at the occurrence. *)

val describe_view : Graded.Theory.Presentation.t -> Graded.Documentation.entity -> part list option
(** As {!describe}, in an already captured read-only printing scope. *)

val alias_expansion_view : Graded.Theory.Presentation.t -> string -> Graded.Kernel.simple_type list ->
  (string * Graded.Parser.occurrence list) option
(** As {!alias_expansion}, in an already captured read-only printing scope. *)
