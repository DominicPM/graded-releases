(** An import alias that nothing in the theory uses, or that nothing would
    use once the names written with it are written at their shortest, is
    hinted, and the hint's fix removes it; a used alias never is. *)
open Graded
open Check

let foundation = Foundation.create (Bootstrap.create ())

let lower = (success (check_document foundation "theory Lower.Basic where\n/// A proposition.\ndef value : prop where value = ⊤\n"))
  .Theory_document.theory

let checked text = success (check_document ~imports:[lower] foundation text)

let hints code (checked : Theory_document.checked) =
  List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  |> List.filter (fun (hint : Diagnostic.t) -> hint.code = code)

let aliases = hints Diagnostic.Import_unused_alias

(* The text with a hint's fix made. *)
let fixed (hint : Diagnostic.t) =
  let text = Source.text hint.primary.source in
  match hint.suggestions with
  | [{edits; _}] ->
      List.sort (fun (left : Diagnostic.edit) (right : Diagnostic.edit) -> compare right.range.start left.range.start) edits
      |> List.fold_left (fun text (edit : Diagnostic.edit) ->
          String.sub text 0 edit.range.start ^ edit.replacement
          ^ String.sub text edit.range.stop (String.length text - edit.range.stop)) text
  | _ -> text

let client body = "theory Client where\n" ^ body

let () =
  run "an alias nothing uses is hinted, and its fix removes it" (fun () ->
      let text = client "open import Lower.Basic as Low\nlemma plain: shows value ⇒ value by (intro; assumption)\n" in
      match aliases (checked text) with
      | [hint] ->
          check_eq "lies on the alias" ~show:Fun.id "as Low" (Source.slice hint.primary);
          check_eq "says so" ~show:Fun.id
            "nothing in the theory uses the alias Low of Lower.Basic, which can be removed" hint.message;
          check "is faded as text nothing needs" (Diagnostic.presentation hint.code = Diagnostic.Unnecessary);
          check_eq "the fix removes it" ~show:Fun.id
            (client "open import Lower.Basic\nlemma plain: shows value ⇒ value by (intro; assumption)\n") (fixed hint);
          check "the fixed theory checks without the hint" (aliases (checked (fixed hint)) = [])
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "an alias used only by names a shorter spelling writes is hinted with their shortening" (fun () ->
      let text = client "open import Lower.Basic as Low\nlemma long: shows Low.value ⇒ value by (intro; assumption)\n" in
      let result = checked text in
      check "the name is hinted shorter" (List.length (hints Diagnostic.Name_shorter result) = 1);
      match aliases result with
      | [hint] ->
          check_eq "says what makes it unused" ~show:Fun.id
            "nothing in the theory uses the alias Low of Lower.Basic once the names written with it are written at \
             their shortest, which removing it does" hint.message;
          check_eq "the fix removes it and writes the names at their shortest" ~show:Fun.id
            (client "open import Lower.Basic\nlemma long: shows value ⇒ value by (intro; assumption)\n") (fixed hint);
          let again = checked (fixed hint) in
          check "the fixed theory checks without either hint"
            (aliases again = [] && hints Diagnostic.Name_shorter again = [])
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "an alias used only by facts a shorter spelling cites is hinted with their shortening" (fun () ->
      let text = client "open import Lower.Basic as Low\nlemma cited: shows value using Low.value.def by simp\n" in
      match aliases (checked text) with
      | [hint] ->
          check_eq "the fix removes it and cites the fact at its shortest" ~show:Fun.id
            (client "open import Lower.Basic\nlemma cited: shows value using value.def by simp\n") (fixed hint);
          let again = checked (fixed hint) in
          check "the fixed theory checks without either hint"
            (aliases again = [] && hints Diagnostic.Name_shorter again = [])
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a used alias is not hinted" (fun () ->
      check "where a binder keeps the qualified name"
        (aliases (checked (client "open import Lower.Basic as Low\n\
                                   lemma bound: shows (λvalue. Low.value ∧ value) = (λvalue. Low.value ∧ value) by refl\n"))
         = []);
      check "where the import does not open the theory"
        (aliases (checked (client "import Lower.Basic as Low\nlemma closed: shows Low.value ⇒ Low.value by (intro; assumption)\n"))
         = []);
      check "where the alias is opened"
        (aliases (checked (client "import Lower.Basic as Low\nopen Low\nlemma opened: shows value ⇒ value by (intro; assumption)\n"))
         = []));
  run "a reused import's hint is found afresh where the names its fix shortens have moved" (fun () ->
      (* The hint on the import has a fix reaching into the later lemma, so
         a check reusing the import and moving that lemma finds it again
         rather than relocating it with the import. *)
      let document version first = success (parse_theory (Source.make ~uri:"file:///Client.grd" ~version
          (client ("open import Lower.Basic as Low\n" ^ first
                   ^ "\nlemma long: shows Low.value ⇒ value by (intro; assumption)\n")))) in
      let old = document 1 "lemma first: shows (⊤) by truth" in
      let initial = Theory.import ~name:old.name foundation [lower] in
      let previous = success (Theory_document.check initial old) in
      check "the previous check hints the alias" (List.length (aliases previous) = 1);
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous}
                               initial (document 2 "lemma first: shows ⊤ by truth")) in
      check_eq "the import is reused" ~show:string_of_int 1 current.reused;
      match aliases current with
      | [hint] ->
          check_eq "the fix writes the current text at its shortest" ~show:Fun.id
            (client "open import Lower.Basic\nlemma first: shows ⊤ by truth\nlemma long: shows value ⇒ value by (intro; assumption)\n")
            (fixed hint)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "the alias of a prelude theory's import is not hinted outside the prelude" (fun () ->
      let unit = (success (check_document foundation "theory Prelude.Unit where\n/// A proposition.\ndef unit : prop where unit = ⊤\n"))
        .Theory_document.theory in
      let aliased text = aliases (success (check_document ~imports:[unit] foundation text)) in
      check "the style rules require it there" (aliased (client "import Prelude.Unit as U\n") = []);
      check "within the prelude it is hinted"
        (List.length (aliased "theory Prelude.Other where\nimport Prelude.Unit as U\n") = 1));
  finish ()
