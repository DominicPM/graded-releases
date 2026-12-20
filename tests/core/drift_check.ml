(** See the interface. *)
open Graded

let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ())
    (Foundation.create (Bootstrap.create ())))

let workspace = lazy (Graded_editor.Workspace.create "../src/mathematics")

let verdict name text =
  let root = Theory_name.of_string name in
  let source = Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text in
  let read requested =
    if requested = root then Ok source else Graded_editor.Workspace.read (Lazy.force workspace) requested in
  match Theory_loader.load !loader ~read root with
  | Ok (updated, _) -> loader := updated; None
  | Error diagnostic -> Some (Diagnostic.to_string diagnostic)

let find_from text start sub =
  let n = String.length sub in
  let rec go i =
    if i + n > String.length text then None
    else if String.equal (String.sub text i n) sub then Some i else go (i + 1) in
  go start

let line_of_failure message =
  Option.bind (find_from message 0 ".grd:") (fun at ->
      let start = at + 5 in
      Scanf.sscanf_opt (String.sub message start (String.length message - start)) "%d" Fun.id)

let lemma_at text line =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let rec up i =
    if i < 0 || i >= Array.length lines then None
    else
      let l = lines.(i) in
      if String.length l > 6 && String.equal (String.sub l 0 6) "lemma " then
        Some (match String.index_opt l ':' with Some stop -> String.sub l 6 (stop - 6) | None -> l)
      else up (i - 1) in
  up (line - 1)

let replace_after ~marker ~sub ~by text =
  match find_from text 0 marker with
  | None -> failwith ("the text has no " ^ marker)
  | Some start -> (
      match find_from text start sub with
      | None -> failwith ("the text has no " ^ sub ^ " after " ^ marker)
      | Some i ->
          String.sub text 0 i ^ by ^ String.sub text (i + String.length sub) (String.length text - i - String.length sub))

let replace_once ~sub ~by text = replace_after ~marker:"" ~sub ~by text
