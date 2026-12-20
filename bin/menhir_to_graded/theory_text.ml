(* The common layout of the generated theories. *)

type provenance = { prefix : string; source : string }

type import = Open of string | Open_as of string * string | Qualified of string * string

let qualified provenance name = provenance.prefix ^ "." ^ name

let import_line = function
  | Open theory -> "open import " ^ theory ^ "\n"
  | Open_as (theory, alias) -> Printf.sprintf "open import %s as %s\n" theory alias
  | Qualified (theory, alias) -> Printf.sprintf "import %s as %s\n" theory alias

let import_theory = function Open theory | Open_as (theory, _) | Qualified (theory, _) -> theory

(* The declarations, inside a context for the bundles if there are any. *)
let declarations ~bundles body =
  let text = String.concat "\n" body in
  if bundles = [] then text
  else
    let indented =
      String.concat "\n"
        (List.map (fun line -> if line = "" then line else "  " ^ line) (String.split_on_char '\n' text))
    in
    (* The text ends in a newline, so the last indented line is empty. *)
    Printf.sprintf "context includes %s where\n\n%s\nend\n" (String.concat " " bundles) indented

let theory ?(bundles = []) provenance ~name ~documentation ~imports body =
  let origin =
    Printf.sprintf "This theory is generated from %s by bin/menhir_to_graded; regenerate it rather than editing it."
      provenance.source
  in
  let imports = List.sort_uniq (fun a b -> compare (import_theory a, a) (import_theory b, b)) imports in
  String.concat ""
    [
      Documentation.paragraphs ~indent:"" (documentation @ [ origin ]);
      Printf.sprintf "theory %s where\n" (qualified provenance name);
      (if imports = [] then "" else "\n" ^ String.concat "" (List.map import_line imports));
      "\n";
      declarations ~bundles body;
    ]
