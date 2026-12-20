(** Documentation comments of the generated theories. *)

(** [doc ~indent text] is [text] as [///] comment lines after [indent], its
    words wrapped so that no line passes 80 columns unless one word does. *)
val doc : indent:string -> string -> string

(** [paragraphs ~indent texts] is each text as by {!doc}, separated by empty
    comment lines. *)
val paragraphs : indent:string -> string list -> string

(** [code text] is [text] as Markdown inline code, delimited by enough
    backquotes that a backquote inside it does not end it. *)
val code : string -> string
