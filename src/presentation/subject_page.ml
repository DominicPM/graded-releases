[@@@warning "+4"]

(** Subject pages; see the interface. *)
open Graded

type t = {name : string; theories : Entity_index.theory list}

let results (theory : Entity_index.theory) = theory.results

let summary (theory : Entity_index.theory) = theory.summary

let path name = "subjects/" ^ name ^ ".html"

let count number one many = Printf.sprintf "%d %s" number (if number = 1 then one else many)

let totals subject =
  Printf.sprintf "%s · %s" (count (List.length subject.theories) "theory" "theories")
    (count (List.fold_left (fun total checked -> total + results checked) 0 subject.theories)
       "checked result" "checked results")

let subjects index ~roots =
  let theories = Entity_index.theories index in
  (* The first root's documentation leads the front page, which presents
     it in place of a subject. *)
  let root theory = match roots with
    | root :: _ -> Theory_name.to_string root = Theory_name.to_string theory
    | [] -> false in
  let subject theory = List.hd (Theory_name.components theory) in
  List.sort_uniq String.compare (List.map (fun (checked : Entity_index.theory) -> subject checked.name) theories)
  |> List.filter_map (fun name ->
      match List.filter (fun (checked : Entity_index.theory) -> subject checked.name = name && not (root checked.name)) theories with
      | [] -> None
      | theories -> Some {name; theories})

(* The theory that introduces a subject: its directory's umbrella, or the
   subject's only theory when it is a single file. *)
let umbrella subject =
  List.find_opt (fun (checked : Entity_index.theory) -> Theory_name.components checked.name = [subject.name; subject.name]
                                     || Theory_name.components checked.name = [subject.name]) subject.theories

let count_span text = Html.element "span" ~attributes:["class", "count"] (Html.text text)

let summary_div html = Html.element "div" ~attributes:["class", "summary"] html

let rows subjects =
  let buffer = Html.buffer 8192 in
  let add = Html.add buffer in
  add (Html.markup "<ul class=\"subjects\">\n");
  List.iter (fun subject ->
      add Html.(element "li" (element "a" ~attributes:["href", path subject.name] (text subject.name)
                               ++ count_span (totals subject)
                               ++ summary_div (Option.fold ~none:empty ~some:summary (umbrella subject)))
                ++ markup "\n")) subjects;
  add (Html.markup "</ul>\n");
  Html.contents buffer

let content subject =
  let path = path subject.name in
  let buffer = Html.buffer 65536 in
  let add markup = Html.add buffer (Html.markup markup) and put = Html.add buffer in
  add "<header class=\"theory\">\n<p class=\"eyebrow\">Subject</p>\n";
  put Html.(element "h1" (text subject.name) ++ markup "\n" ++ element "p" ~attributes:["class", "meta"] (text (totals subject))
            ++ markup "\n");
  Option.iter (fun checked ->
      let introduction = summary checked in
      if not (Html.is_empty introduction) then
        put Html.(element "div" ~attributes:["class", "doc"] introduction ++ markup "\n"))
    (umbrella subject);
  add "</header>\n";
  (* The theories at the subject's top level, then those of each directory
     within it under a heading of its own, each in name order and indented
     by its depth below them. *)
  let directory theory = match Theory_name.components theory with
    | _ :: directory :: _ :: _ -> Some directory
    | _ -> None in
  let list depth theories =
    add "<ul class=\"theories\">\n";
    List.iter (fun (checked : Entity_index.theory) ->
        let proved = results checked in
        let depth = min 3 (max 0 (List.length (Theory_name.components checked.name) - depth)) in
        put Html.(element "li" ~attributes:["class", "depth-" ^ string_of_int depth]
                    (element "a" ~attributes:["href", Entity_index.page checked.name] (text (Theory_name.to_string checked.name))
                     ++ (if proved = 0 then empty else count_span (count proved "result" "results"))
                     ++ summary_div (summary checked))
                  ++ markup "\n")) theories;
    add "</ul>\n" in
  let top = List.filter (fun (checked : Entity_index.theory) -> directory checked.name = None) subject.theories in
  if top <> [] then list 2 top;
  let directories = List.sort_uniq String.compare (List.filter_map (fun (checked : Entity_index.theory) -> directory checked.name) subject.theories) in
  List.iter (fun name ->
      let members = List.filter (fun (checked : Entity_index.theory) -> directory checked.name = Some name) subject.theories in
      put Html.(markup "<section class=\"area\" id=\"" ++ attribute name ++ markup "\">\n"
                ++ element "h2" (element "a" ~attributes:["href", Layout.self ~path name] (text name)
                                 ++ count_span (count (List.length members) "theory" "theories"))
                ++ markup "\n");
      list 3 members;
      add "</section>\n") directories;
  let outline = if directories = [] then None else Some Html.(markup "<ol>\n" ++ concat (List.map (fun name ->
      element "li" ~attributes:["class", "level-2"] (element "a" ~attributes:["href", Layout.self ~path name] (text name))
      ++ markup "\n") directories) ++ markup "</ol>\n") in
  {Page_content.path; title = subject.name; outline;
   description = Printf.sprintf "The %s of %s in the Graded library, each with its summary."
       (count (List.length subject.theories) "theory" "theories") subject.name;
   trail = [Html.markup "<a href=\"index.html#subjects\">Subjects</a>";
            Html.element "span" ~attributes:["aria-current", "page"] (Html.text subject.name)];
   theory = None; body_html = Html.contents buffer}
