(** Fast import-graph and public-owner checks over parsed library sources. *)
type report = { theories : int; directories : int; reachable : int; errors : string list }

(** Check documents identified by their qualified source paths. Includes the
    implicit prelude edges, exact public owners, headers and import cycles.
    Public imports are reserved for directory owners. *)
val analyse : (string * Graded.Theory_syntax.t) list -> report

(** Parse every physical [.grd] source under [root], then analyse the graph. *)
val audit : string -> report
