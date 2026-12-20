(** Documentation transported as structure, never as executable evidence. *)
type inline =
  | Text of string | Code of string | Emphasis of inline list | Strong of inline list
  | Link of inline list * string option
  | Reference of { label : inline list; target : Graded.Documentation.entity option; automatic : bool }
  | Math of string | Break

type block =
  | Paragraph of inline list | Heading of int * inline list
  | Listing of { language : string; text : string }
  | Diagram of { language : string; caption : string; text : string }
  | List of block list list | Quote of block list
  | Preserved of string
      (** Material a native renderer cannot express remains in the companion. *)

type t = private { blocks : block list; original : string; source : Graded.Source.range }
val of_documentation : Graded.Documentation.t -> t

type rendering = { body : string; companion : string; notices : string list }
type destination = { name : string; uri : string option }
type linker = Graded.Documentation.entity -> destination option
(** Resolve references after target names and placement have been allocated.
    Automatic labels use the target name; explicit prose labels are retained. *)

val markdown : target_language:string -> linker:linker -> t -> rendering
(** Foreign and unlabelled code examples are explicitly text, so rustdoc
    cannot mistake Graded source for executable Rust. *)

val odoc : linker:linker -> t -> rendering

type ocaml_doc =
  | Comment of Pretty.t
      (** A doc comment laid out as ocamlformat lays it out: paragraphs filled
          to the margin, continuation lines four columns in, verbatim blocks
          on their own lines. *)
  | Attribute of string
      (** The quoted payload of the equivalent [ocaml.doc] attribute, used
          when the text is lexically hazardous, so that comment terminators
          and quoted strings cannot corrupt the generated syntax. *)

val ocaml_doc : linker:linker -> t -> ocaml_doc * string list
(** The OCaml documentation of an item and its rendering notices. *)

val with_sections : t option -> (string * t) list -> t option
(** Append a section headed "Source constructor [name]" for each named
    document, so that a type presented by a native one keeps its source
    constructors' documentation in its own single doc block. *)

val rust_attachment : rendering -> string
