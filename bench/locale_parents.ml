(** Cost of declaring locales with fact-heavy parents: [locale_parents.exe
    [LEVELS [FACTS [PARAMETERS]]]]. A synthetic tower: level 0 states
    [FACTS] lemmas under [PARAMETERS] propositional parameters and chained
    assumptions, and each higher level is a locale composed of two distinct
    instances of the level below, so every fact crosses each level twice.
    With [FORCE] set, every fact of the tower is then asked for; with
    [BODY], a lemma is proved in the last locale.
    Prints the time to check the tower up to each level, so the difference
    between consecutive lines is the cost of declaring that locale alone.
    Timings are observations, not test gates. *)
open Graded

let parameters_of prefix n = List.init n (fun i -> Printf.sprintf "%s%d" prefix i)

let level0 ~facts ~parameters =
  let ps = parameters_of "p" parameters in
  let buffer = Buffer.create 1024 in
  Buffer.add_string buffer (Printf.sprintf "locale L0 =\n    fixes %s : prop\n" (String.concat " " ps));
  List.iteri (fun i _ ->
      if i + 1 < parameters then
        Buffer.add_string buffer (Printf.sprintf "    %s a%d: p%d ⇒ p%d\n" (if i = 0 then "assumes" else "and") i i (i + 1))) ps;
  Buffer.add_string buffer "where\n";
  for f = 0 to facts - 1 do
    let i = f mod (parameters - 1) in
    Buffer.add_string buffer
      (Printf.sprintf "  lemma f%d: shows (p%d ⇒ p%d) ∧ (p%d ⇒ p%d) by (split; exact a%d; exact a%d)\n" f i (i + 1) i (i + 1) i i)
  done;
  Buffer.add_string buffer "end\n";
  Buffer.contents buffer

let level k ~parameters =
  let rs = parameters_of "r" parameters in
  let args shift = String.concat " " (List.init parameters (fun i -> List.nth rs ((i + shift) mod parameters))) in
  Printf.sprintf "locale L%d =\n    Left: L%d %s\n  + Right: L%d %s\n  + fixes %s : prop\n  where\nend\n"
    k (k - 1) (args 0) (k - 1) (args 1) (String.concat " " rs)

let check ?(force = false) text =
  let source = Source.make ~uri:"file:///Tower.grd" ~version:0 ("theory Tower where\n" ^ text) in
  match Theory_syntax.parse source with
  | Error diagnostic -> failwith (Diagnostic.to_string (fst diagnostic))
  | Ok document ->
      let base = Foundation.create (Bootstrap.create ()) in
      match Theory_document.check (Theory.import ~name:document.name base []) document with
      | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
      | Ok checked ->
          let declared = Unix.gettimeofday () in
          if force then ignore (List.length (Theory.facts checked.theory));
          Unix.gettimeofday () -. declared

let () =
  let arg i default = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else default in
  let levels = arg 1 3 and facts = arg 2 20 and parameters = arg 3 6 in
  let force = Sys.getenv_opt "FORCE" <> None and body = Sys.getenv_opt "BODY" <> None in
  let text = ref (level0 ~facts ~parameters) in
  for k = 0 to levels do
    if k > 0 then text := !text ^ level k ~parameters;
    Gc.full_major ();
    let start = Unix.gettimeofday () in
    let source = if body then !text ^ Printf.sprintf "context L%d where\n  lemma use: shows ⊤ by truth\nend\n" k else !text in
    let forced = check ~force source in
    Printf.printf "levels=%d facts=%d parameters=%d up to L%d: %.3fs%s\n%!" levels facts parameters k (Unix.gettimeofday () -. start)
      (if force then Printf.sprintf " (of which %.3fs deriving every fact)" forced else "")
  done
