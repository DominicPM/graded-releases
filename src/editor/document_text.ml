[@@@warning "+4"]

(** Lexing a whole document is the dominant cost of a positional query, so the
    tokens of a snapshot are computed once and kept with it. *)
open Graded

type t = { source : Source.t; tokens : Lexer.token array Shared_lazy.t }

let scan source =
  let prefix = ref [||] in
  try Lexer.scan_theory ~on_failure:(fun tokens -> prefix := tokens) (Source.whole source)
  with Lexer.Error _ -> !prefix

let make source = {source; tokens = Shared_lazy.make (fun () -> scan source)}

let source text = text.source

let tokens text = Shared_lazy.force text.tokens
