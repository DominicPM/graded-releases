[@@@warning "+4"]

open Graded

(* Relocate only declarations introduced after the retained context anchor.
   Token ranges exclude comments, documentation, headings and literals. Join
   adjacent member-name tokens (such as [c.def]) before matching the complete
   canonical name. *)
let relocate ~anchor ~final ~destination text =
  let original = Theory_name.to_string (Theory.name anchor) in
  let names = Hashtbl.create 32 in
  let prefix = original ^ "." in
  let remember name =
    let name = Ident.to_string name in
    if String.starts_with ~prefix name then
      Hashtbl.replace names name (destination ^ String.sub name (String.length original) (String.length name - String.length original)) in
  List.iter (fun (entity : Documentation.entity) -> remember entity.name) (Theory.declared_since anchor final);
  (* Interpretation facts are intentionally absent from the declaration
     registry, but their privately created names must move with the recipe. *)
  List.iter (fun (name, _) ->
      if Option.is_none (Theory.find_fact anchor name) then remember name) (Theory.fact_index final);
  let input = Source.make ~uri:"research:///input" ~version:0 text in
  let tokens = Lexer.scan_theory (Source.whole input) in
  let output = Buffer.create (String.length text) in
  let cursor = ref 0 and index = ref 0 in
  let replacements = Hashtbl.create 16 in
  while !index < Array.length tokens do
    let token = tokens.(!index) in
    (* Only a name is rewritten. *)
    (match[@warning "-4"] token.kind with
     | Lexer.Name first ->
         let name = Buffer.create 32 in
         Buffer.add_string name first;
         let stop = ref token.range.stop in
         let more = ref true in
         while !more && !index + 2 < Array.length tokens do
           let dot = tokens.(!index + 1) and next = tokens.(!index + 2) in
           match dot.kind, next.kind with
           | Lexer.Symbol ".", Lexer.Name part when dot.range.start = !stop && next.range.start = dot.range.stop ->
               Buffer.add_char name '.'; Buffer.add_string name part;
               stop := next.range.stop; index := !index + 2
           | _ -> more := false
         done;
         let name = Buffer.contents name in
         (match Hashtbl.find_opt names name with
          | None -> ()
          | Some replacement ->
              Buffer.add_substring output text !cursor (token.range.start - !cursor);
              Buffer.add_string output replacement;
              cursor := !stop;
              Hashtbl.replace replacements name replacement)
     | _ -> ());
    incr index
  done;
  Buffer.add_substring output text !cursor (String.length text - !cursor);
  Buffer.contents output, (Hashtbl.to_seq replacements |> List.of_seq |> List.sort Stdlib.compare)
