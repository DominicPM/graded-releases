(** The common layout of the generated theories. *)

(** What every generated theory is told about its origin. *)
type provenance = {
  prefix : string;  (** The theory path of the generated directory, such as [Language.OCaml.Source]. *)
  source : string;  (** The grammar the theories come from, as a phrase, such as [parsing/parser.mly of OCaml 5.5.1]. *)
}

(** An import of a generated theory. *)
type import =
  | Open of string  (** [open import T]: the theory's names are in scope unqualified. *)
  | Open_as of string * string
      (** [open import T as A]: the theory's names are in scope unqualified, and also as [A.x], which
          names one that another open shares. *)
  | Qualified of string * string  (** [import T as A]: the theory's names are written [A.x]. *)

(** [theory provenance ~name ~documentation ~imports body] is the text of the
    theory [prefix.name]: its documentation paragraphs, followed by a last
    paragraph naming the source and the generator, the header, the imports
    (sorted by theory and without repetition) and [body], the declarations,
    each ending in a newline and separated by a blank line. With [bundles],
    the declarations are stated inside [context includes bundles where …
    end], indented by two columns. *)
val theory :
  ?bundles:string list -> provenance -> name:string -> documentation:string list -> imports:import list -> string list -> string

(** [qualified provenance name] is [prefix.name]. *)
val qualified : provenance -> string -> string
