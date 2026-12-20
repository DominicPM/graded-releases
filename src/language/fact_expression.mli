(** Located theorem references and proof-producing transformations. Parsing
    does not resolve names or inspect kernel theorems. *)
type t = {
  name : Ident.t;
  literal : Source.range option;
  (** [‹proposition›]: the fact in scope that states the proposition, as in
      Isar; its [name] is then a placeholder. *)
  index : int option;
  site : Source.range;
  (** The name as written, or the whole [‹p›] of a literal. *)
  transformations : transformation list;
  locations : Source.range list;
  (** The source of each transformation, in the same order, from its name to
      the separator that ends it, so a failure can be reported where it is. *)
  range : Source.range;
}
and transformation =
  | With of t list
      (** [OF facts]: discharge the leading premises with the facts, in order. *)
  | Of of Source.range list
  | Where of (string * Source.range) list
      (** [where x = t and y = u]: each value runs, unparenthesised if need
          be, to the [and], [,] or [\]] that ends its binding. A binding
          whose name is a type variable, as [where α = ℝ] is, binds the
          fact's type variable of that name to a type. *)
  | Case_names of string list
  | Symmetric
  | Simplified of t list

val parse : ?cancelled:(unit -> bool) -> Source.range -> (t list, Diagnostic.t) result
(** References are separated by whitespace, and [‹p›] cites a fact by its
    statement. [cancelled] is checked during lexing and long qualified names. A one-based [(n)] selects a bundle
    member; [n] is a numeral written in decimal that is a {!decimal_index}. Square brackets enclose transformations, separated by commas.
    An [of] term is written without whitespace, as [⌜φ⌝] is, or
    parenthesised; a [where] value need not be. *)

val decimal_index : string -> int option
(** A selection index: nonempty unsigned decimal digits denoting a positive
    number. Signs, prefixes, separators and spaces are not indices. *)

val selection_message : string
(** The rejection for a selection that is not a {!decimal_index}. *)

val documentation : (string * string) list
(** Fact transformation descriptions shared by completion and hover. *)

val transformations : string list
(** The fact transformations {!parse} reads, as [OF] and [of], each named
    in {!documentation}. *)
