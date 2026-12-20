(** OCaml source generation with a map back to embedded theory fragments. *)
type t

type builder

val create : unit -> builder

val generated : builder -> string -> unit

val fragment : builder -> Graded.Source.range -> unit
(** Copy exact bytes and retain their original document coordinates. *)

val expansion : builder -> origin:Graded.Source.range -> string -> unit
(** Generated text whose errors refer to one source construct as a whole. *)

val finish : builder -> uri:string -> t

val text : t -> string

val warnings : t -> string -> Graded.Diagnostic.t list
(** The compiler's warnings, in its order, as [extension.warning] warnings
    at their exact places in the embedded fragments, each naming the OCaml
    warning number and name. Warnings about generated text are omitted. *)

val diagnostic : t -> fallback:Graded.Source.range -> string -> Graded.Diagnostic.t
(** Map the compiler's byte columns, on one line or across a line range, to
    the original UTF-8 snapshot. The error's own (first) location is primary;
    later locations, such as a signature mismatch's expected and actual
    declarations, are related and keep their explanation. The message is the
    compiler text after the primary header; each later location header is
    rewritten to [URI:line:column-line:column:] with its explanation
    preserved. Without a mapped header the primary location is [fallback]. *)
