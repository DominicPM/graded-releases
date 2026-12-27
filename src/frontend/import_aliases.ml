[@@@warning "+4"]

(** Unused import alias hints; see the interface. *)

(* A character of an ASCII name. A byte of a multi-byte character is not,
   so a spelling after one is read as beginning there, which finds a use
   where in doubt. *)
let name_character = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true | _ -> false

let within (outer : Source.range) offset = outer.start <= offset && offset < outer.stop

(* The offsets at which the text writes [alias] qualifying a name: [alias.]
   neither continuing a name nor a component after another, and followed
   by the beginning of a name. *)
let qualifying text alias =
  let length = String.length text and prefix = alias ^ "." in
  let rec from start found = match Text.find ~from:start text prefix with
    | None -> List.rev found
    | Some at ->
        let after = at + String.length prefix in
        let begins = at = 0 || not (name_character text.[at - 1] || text.[at - 1] = '.') in
        let names = after < length && (name_character text.[after] || Char.code text.[after] >= 0x80) in
        from (at + 1) (if begins && names then at :: found else found) in
  from 0 []

(* The fix of a [name.shorter] hint that writes the alias's use at [offset]
   without the alias, if there is one. *)
let shortening shortened alias offset =
  List.find_map (fun (hint : Diagnostic.t) ->
      if not (within hint.primary offset) then None
      else match hint.suggestions with
        | {edits = [edit]; _} :: _ when not (String.starts_with ~prefix:(alias ^ ".") edit.replacement) -> Some edit
        | _ -> None) shortened

let hints (document : Theory_syntax.t) ~shortened =
  let source = document.source in
  let text = Source.text source in
  match Lexer.scan_theory (Source.whole source) with
  | exception Lexer.Error _ -> []
  | tokens ->
      (* Outside the prelude, a prelude theory is imported only with an
         alias, since the prelude supplies it otherwise: that alias is not
         hinted. *)
      let required path = Namespace.in_prelude (Theory_name.of_ident path) && not (Namespace.in_prelude document.name) in
      let imports = List.filter_map (fun (command : Theory_syntax.command) -> match[@warning "-4"] command.node with
          | Import {path; alias = Some alias; _} when not (required path) -> Some (command.range, path, alias)
          | _ -> None) document.commands in
      List.filter_map (fun ((import : Source.range), path, alias) ->
          let own = List.filter (fun (token : Lexer.token) -> within import token.range.start) (Array.to_list tokens) in
          (* The alias as written: [as] and the name after it, and the end
             of the path before them. *)
          let rec written = function
            | (before : Lexer.token) :: (keyword : Lexer.token) :: (name : Lexer.token) :: _
              when Lexer.spelled keyword "as" && Lexer.spelled name alias -> Some (before, keyword, name)
            | _ :: rest -> written rest
            | [] -> None in
          match written own with
          | None -> None
          | Some (before, keyword, name) ->
              let outside offset = not (within import offset) in
              let standing = Array.exists (fun (token : Lexer.token) ->
                  outside token.range.start && Lexer.spelled token alias) tokens in
              let uses = List.filter outside (qualifying text alias) in
              let fixes = List.map (shortening shortened alias) uses in
              if standing || List.mem None fixes then None
              else
                let shortenings = List.filter_map Fun.id fixes in
                let place = Source.range source keyword.range.start name.range.stop in
                let removal = {Diagnostic.range = Source.range source before.range.stop name.range.stop; replacement = ""} in
                let message =
                  if shortenings = [] then
                    Printf.sprintf "nothing in the theory uses the alias %s of %s, which can be removed" alias (Ident.to_string path)
                  else
                    Printf.sprintf "nothing in the theory uses the alias %s of %s once the names written with it are \
                                    written at their shortest, which removing it does" alias (Ident.to_string path) in
                Some {(Diagnostic.information ~code:Diagnostic.Import_unused_alias ~phase:Diagnostic.Declaration place message)
                      with suggestions = [{title = "Remove the alias " ^ alias; edits = removal :: shortenings}]}) imports
