(** Reading the generator's tab-separated tables.

    A table has one row per line, its columns separated by tabs. Blank lines
    and lines beginning with [#] are comments. *)

(** [rows path] is the rows of the table [path] with their line numbers, in file
    order, each split at its tabs. *)
val rows : string -> (int * string list) list

(** [fail path line message] fails with [Failure] naming the file and line. *)
val fail : string -> int -> string -> 'a
