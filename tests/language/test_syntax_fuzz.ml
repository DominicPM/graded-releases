(* Damaged theory text, cut short or with tokens deleted, through the lexer
   and the theory parser, and damaged statements through the term reader
   with the library's notation: each answers with its result or a
   diagnostic located in the text, and never with another exception. The
   library's own sources and facts are the material, sampled with a seeded
   generator, and the work is bounded by the sample's size. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Data.List.Basic"; "Sets.Set.Basic"] end)

let root = "../src/mathematics"

(* Files small enough that every prefix of each is parsed: a few seconds in
   all. *)
let smallest = 1_000 and largest = 2_500 and sample = 6

(* Token deletions per sampled file, each of one to three tokens. *)
let deletions = 60

(* Statements sampled from the library's facts, and the damaged copies of
   each read as terms. *)
let statements_sampled = 60 and term_damages = 20

(* Where a diagnostic must point: into the text it reports on. *)
let located (source : Source.t) (diagnostic : Diagnostic.t) =
  let range = diagnostic.primary in
  Source.uri range.source = Source.uri source
  && 0 <= range.start && range.start <= range.stop && range.stop <= String.length (Source.text source)

(* The failure, if any, of reading [text] as a theory: lexing it, then
   parsing it. A source is UTF-8 by construction, and text that is not is
   refused before either sees it. *)
let damage text =
  if not (String.is_valid_utf_8 text) then
    match Source.make ~uri:"file:///Damaged.grd" ~version:0 text with
    | _ -> Some "a source is made of text that is not UTF-8"
    | exception Invalid_argument _ -> None
  else
  let source = Source.make ~uri:"file:///Damaged.grd" ~version:0 text in
  let outcome description = function
    | Ok () -> None
    | Error diagnostic when located source diagnostic -> None
    | Error (diagnostic : Diagnostic.t) ->
        Some (Printf.sprintf "%s reports outside the text, at %d-%d: %s" description
                diagnostic.primary.start diagnostic.primary.stop diagnostic.message) in
  let guarded description action =
    match action () with
    | result -> outcome description result
    | exception exn when not (Control_exception.is_control exn) ->
        Some (Printf.sprintf "%s raises %s" description (Printexc.to_string exn)) in
  match guarded "the lexer" (fun () ->
      match Lexer.scan_theory (Source.whole source) with
      | _ -> Ok ()
      | exception Lexer.Error diagnostic -> Error diagnostic) with
  | Some failure -> Some failure
  | None -> guarded "the parser" (fun () -> Result.map ignore (parse_theory source))

let () =
  run "every prefix of sampled library theories lexes and parses or is located" (fun () ->
      let state = random_state [| 2026; 10; 18 |] in
      let candidates = List.filter (fun path ->
          let size = (Unix.stat path).Unix.st_size in smallest <= size && size <= largest)
          (Library_fixture.source_files root) in
      check "the library has small theories to sample" (List.length candidates >= sample);
      let chosen = List.init sample (fun _ ->
          List.nth candidates (Random.State.int state (List.length candidates))) in
      List.iter (fun path ->
          let text = In_channel.with_open_bin path In_channel.input_all in
          (* Every prefix, cut at every byte, so also inside a character. *)
          let rec prefixes length =
            if length <= String.length text then
              match damage (String.sub text 0 length) with
              | Some failure -> check (Printf.sprintf "%s cut to %d bytes: %s" path length failure) false
              | None -> prefixes (length + 1) in
          prefixes 0;
          (* Tokens deleted at random from the whole text. *)
          let source = Source.make ~uri:"file:///Sampled.grd" ~version:0 text in
          let tokens = Lexer.scan_theory (Source.whole source) in
          for trial = 1 to deletions do
            let count = 1 + Random.State.int state 3 in
            let deleted = List.sort_uniq compare
                (List.init count (fun _ -> Random.State.int state (Array.length tokens))) in
            let buffer = Buffer.create (String.length text) in
            let position = List.fold_left (fun position index ->
                let range = tokens.(index).Lexer.range in
                if range.start < position then position
                else (Buffer.add_string buffer (String.sub text position (range.start - position)); range.stop))
                0 deleted in
            Buffer.add_string buffer (String.sub text position (String.length text - position));
            match damage (Buffer.contents buffer) with
            | Some failure ->
                check (Printf.sprintf "%s, trial %d, without tokens %s: %s" path trial
                         (String.concat ", " (List.map string_of_int deleted)) failure) false
            | None -> ()
          done) chosen);

  run "damaged statements read with the library's notation or are located" (fun () ->
      let state = random_state [| 2026; 11; 15 |] in
      let local = List.fold_left (fun local namespace -> fst (Theory.execute local ("open " ^ namespace)))
          (Theory.import ~name:(Theory_name.of_string "Fuzz") Fixture.theory [])
          ["Arithmetic.Natural.Addition"; "Data.List.Basic"; "Sets.Set.Basic"] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let statements = List.concat_map (fun (fact : Theory.fact) -> List.map Kernel.conclusion fact.theorems)
          (Theory.facts local) |> Array.of_list in
      check "the library supplies statements to damage" (Array.length statements >= 100);
      (* The failure, if any, of reading [text] as a term. *)
      let damage text =
        let source = Source.make ~uri:"memory:///Damaged" ~version:0 text in
        match Parser.parse_term_range syntax ~scope (Source.whole source) with
        | Ok _ -> None
        | Error diagnostic when located source diagnostic -> None
        | Error (diagnostic : Diagnostic.t) ->
            Some (Printf.sprintf "reports outside the text, at %d-%d: %s" diagnostic.primary.start
                    diagnostic.primary.stop diagnostic.message)
        | exception exn when not (Control_exception.is_control exn) ->
            Some ("raises " ^ Printexc.to_string exn) in
      for sample = 1 to statements_sampled do
        let text = Printer.string_of_term_in (Printer.options syntax) scope
            statements.(Random.State.int state (Array.length statements)) in
        let tokens = Lexer.scan (Source.whole (Source.make ~uri:"memory:///Printed" ~version:0 text)) in
        let piece index = let range = tokens.(index).Lexer.range in String.sub text range.start (range.stop - range.start) in
        let count = Array.length tokens in
        for trial = 1 to term_damages do
          (* The tokens in order, one to three of them deleted, repeated or
             exchanged with another, rejoined with spaces. *)
          let pieces = Array.init count piece in
          let edits = 1 + Random.State.int state 3 in
          let deleted = Array.make count false in
          for _ = 1 to edits do
            let index = Random.State.int state count and other = Random.State.int state count in
            match Random.State.int state 3 with
            | 0 -> deleted.(index) <- true
            | 1 -> pieces.(index) <- pieces.(index) ^ " " ^ pieces.(other)
            | _ -> let held = pieces.(index) in pieces.(index) <- pieces.(other); pieces.(other) <- held
          done;
          let damaged = String.concat " " (List.filteri (fun index _ -> not deleted.(index)) (Array.to_list pieces)) in
          match damage damaged with
          | Some failure -> check (Printf.sprintf "statement %d, trial %d, %S: %s" sample trial damaged failure) false
          | None -> ()
        done
      done);
  finish ()
