(** The Sail translator's copies of the prover's tables agree with the prover.

    The translator is built apart from Graded, in its own switch, so it keeps
    its own list of Graded's reserved words and its own table of the
    precedence and associativity of each operator it prints. This test reads
    both from the translator's sources and compares them with the prover's
    reserved words and with the notation declarations of the library
    theories that the translator's binding table names as each operator's
    owners and of the prelude, so that a copy that has drifted fails here rather than as a
    misparsed specification. It also checks that every role the translator
    names literally is a role of its binding table, and that every notation
    template of the table is an atomic notation that an owner declares. *)
open Graded
open Check

let translator = "../bin/sail_to_graded"
let mathematics = "../src/mathematics"

let read path = In_channel.with_open_bin path In_channel.input_all

(* The contents of each double-quoted string of a text, in order. *)
let strings text =
  let pattern = Str.regexp {|"\([^"]*\)"|} in
  let rec scan from found =
    match Str.search_forward pattern text from with
    | exception Not_found -> List.rev found
    | _ -> let content = Str.matched_group 1 text in scan (Str.match_end ()) (content :: found) in
  scan 0 []

(* The words of [Naming.keywords], the quoted strings between its binding
   and the next one. *)
let translator_keywords () =
  let text = read (Filename.concat translator "naming.ml") in
  let start = Str.search_forward (Str.regexp_string "let keywords =") text 0 in
  let stop = Str.search_forward (Str.regexp_string "\nlet ") text (start + 1) in
  strings (String.sub text start (stop - start))

type fixity = {precedence : int; associativity : string}

let show_fixity fixity = Printf.sprintf "%s at %d" fixity.associativity fixity.precedence

(* Each [operator "SYMBOL" PRECEDENCE ASSOCIATIVITY] of the printer, with the
   associativity named as a notation declaration names it. *)
let translator_operators () =
  let text = read (Filename.concat translator "graded.ml") in
  let pattern = Str.regexp {|operator "\([^"]+\)" \([0-9]+\) \(Left\|Right\|Neither\)|} in
  let rec scan from found =
    match Str.search_forward pattern text from with
    | exception Not_found -> List.rev found
    | at ->
        let associativity = match Str.matched_group 3 text with
          | "Left" -> "infixl" | "Right" -> "infixr" | _ -> "infix" in
        let entry = Str.matched_group 1 text, {precedence = int_of_string (Str.matched_group 2 text); associativity} in
        scan (at + 1) (entry :: found) in
  scan 0 []

(* The roles of the binding table, each with its notation and the theories
   that own it. *)
let bindings () =
  read (Filename.concat translator "library.tsv") |> String.split_on_char '\n'
  |> List.filter_map (fun line ->
      if line = "" || line.[0] = '#' then None else
      match String.split_on_char '\t' line with
      | [role; name; owners] -> Some (role, name, List.filter (( <> ) "") (String.split_on_char ',' owners))
      | [role; name] -> Some (role, name, [])
      | _ -> failwith ("malformed binding table line: " ^ line))

(* The fixity of each infix notation the theory at a path declares for a
   symbol, among its spellings. *)
let declared path symbol =
  let pattern = Str.regexp {|^[ ]*notation [A-Za-z_0-9]+ *: *\(infix[lr]?\) \(\("[^"]+"\( *| *\)?\)+\) at \([0-9]+\)|} in
  let rec scan text from found =
    match Str.search_forward pattern text from with
    | exception Not_found -> found
    | at ->
        let associativity = Str.matched_group 1 text in
        let precedence = int_of_string (Str.matched_group 5 text) in
        let spellings = strings (Str.matched_group 2 text) in
        scan text (at + 1) (if List.mem symbol spellings then {precedence; associativity} :: found else found) in
  scan (read path) 0 []

(* The atomic notations the theory at a path declares, each as a binding
   table template: its tokens with [·] for each slot, without spaces. A
   notation is atomic when it is declared at the precedence of an atom,
   1001, and every slot takes a term at the loosest level, 0, which is how
   the translator prints a template. *)
let declared_templates path =
  let declaration = Str.regexp {|^[ ]*notation [A-Za-z_0-9]+ *: *\(.*\) at \([0-9]+\) *=|} in
  let item = Str.regexp {|"\([^"]*\)"\|[A-Za-z_][A-Za-z_0-9']*:\([0-9]+\)|} in
  let template pattern =
    let rec scan from found =
      match Str.search_forward item pattern from with
      | exception Not_found -> Some (String.concat "" (List.rev found))
      | _ ->
          let next = Str.match_end () in
          (match Str.matched_group 1 pattern with
           | token -> scan next (token :: found)
           | exception Not_found ->
               if Str.matched_group 2 pattern = "0" then scan next ("·" :: found) else None) in
    scan 0 [] in
  let rec scan text from found =
    match Str.search_forward declaration text from with
    | exception Not_found -> found
    | at ->
        let pattern = Str.matched_group 1 text and precedence = Str.matched_group 2 text in
        let found =
          match template pattern with
          | Some declared when precedence = "1001" -> declared :: found
          | _ -> found in
        scan text (at + 1) found in
  scan (read path) 0 []

let without_spaces text = String.concat "" (String.split_on_char ' ' text)

let theory_path theory =
  let prefix = "qualified " in
  let theory =
    if String.starts_with ~prefix theory then
      String.sub theory (String.length prefix) (String.length theory - String.length prefix)
    else theory in
  let relative = String.concat "/" (String.split_on_char '.' theory) ^ ".grd" in
  match Repository_libraries.root (Theory_name.of_string theory) with
  | None -> failwith ("no library owns the theory " ^ theory ^ " that the binding table names")
  | Some root ->
      let path = Filename.concat root relative in
      if Sys.file_exists path then path else failwith ("the binding table names no theory at " ^ path)

(* The theories of the prelude, which every theory imports, and so the
   owners of a notation the binding table gives no owner for. *)
let prelude () =
  let directory = Filename.concat mathematics "Prelude" in
  Sys.readdir directory |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".grd")
  |> List.sort String.compare |> List.map (Filename.concat directory)

(* The roles the translator's sources name literally, as the argument of
   [library], [infix], [use] or [Library.name], [has] or [owners]: a role is
   a string, so one that the binding table lacks fails only when the
   translation reaches it. *)
let named_roles () =
  let pattern = Str.regexp {|\b\(Filename\.concat library\|library\|infix\|use\|Library\.name\|Library\.has\|Library\.owners\) "\([^"]+\)"|} in
  let roles file =
    let text = read (Filename.concat translator file) in
    let rec scan from found =
      match Str.search_forward pattern text from with
      | exception Not_found -> found
      | _ ->
          let found =
            if Str.matched_group 1 text = "Filename.concat library" then found
            else (file, Str.matched_group 2 text) :: found in
          scan (Str.match_end ()) found in
    scan 0 [] in
  Sys.readdir translator |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".ml")
  |> List.sort String.compare |> List.concat_map roles

let () =
  run "the translator reserves exactly the prover's reserved words" (fun () ->
      let prover = List.sort_uniq String.compare (Keywords.reserved @ Keywords.term_keywords) in
      let copied = List.sort_uniq String.compare (translator_keywords ()) in
      let missing = List.filter (fun word -> not (List.mem word copied)) prover in
      let extra = List.filter (fun word -> not (List.mem word prover)) copied in
      check_eq "missing from Naming.keywords" ~show:(String.concat " ") [] missing;
      check_eq "not reserved by the prover" ~show:(String.concat " ") [] extra);
  run "each printed operator has the fixity of its library notation" (fun () ->
      let operators = translator_operators () in
      check "the printer's operator table is read" (List.length operators > 10);
      List.iter (fun (role, name, owners) ->
          match List.assoc_opt name operators with
          | None -> ()
          | Some fixity ->
              let declarations = List.concat_map (fun path -> declared path name)
                  (List.map theory_path owners @ prelude ()) in
              check (Printf.sprintf "an owner of %s declares %s" role name) (declarations <> []);
              List.iter (fun declaration ->
                  check_eq (Printf.sprintf "%s %s" role name) ~show:show_fixity declaration fixity) declarations)
        (bindings ()));
  run "each notation template is an atomic notation of an owner" (fun () ->
      let slot = Str.regexp_string "·" in
      let templates = List.filter (fun (_, text, _) ->
          match Str.search_forward slot text 0 with _ -> true | exception Not_found -> false) (bindings ()) in
      check "the binding table has a notation template" (templates <> []);
      List.iter (fun (role, text, owners) ->
          let declared = List.concat_map declared_templates (List.map theory_path owners @ prelude ()) in
          check (Printf.sprintf "an owner of %s declares the atomic notation %s" role text)
            (List.mem (without_spaces text) declared))
        templates);
  run "each role the translator names is in its binding table" (fun () ->
      let roles = List.map (fun (role, _, _) -> role) (bindings ()) in
      let named = named_roles () in
      check "the translator's roles are read" (List.length named > 100);
      List.iter (fun (file, role) -> check (Printf.sprintf "%s names the role %s" file role) (List.mem role roles)) named);
  finish ()
