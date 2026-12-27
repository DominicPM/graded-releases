(** Source locations must survive Unicode and preserve document versions. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let () =
  run "snapshot storage accounts line indexes and URI independently of text length" (fun () ->
      let length = 65536 in
      let flat = Source.make ~uri:"same" ~version:0 (String.make length 'x') in
      let lines = Source.make ~uri:"same" ~version:0 (String.make length '\n') in
      check_eq "each additional line owns one machine-word offset" ~show:string_of_int
        (length * (Sys.word_size / 8)) (Source.retained_bytes lines - Source.retained_bytes flat);
      let long_uri = Source.make ~uri:(String.make length 'u') ~version:0 "" in
      check "a URI has storage even when the document is empty" (Source.retained_bytes long_uri > length);
      let before = Source.retained_bytes lines in
      ignore (Source.position lines length);
      check "coordinate queries do not change the immutable snapshot reservation" (Source.retained_bytes lines = before);
      let revised = Source.change flat ~version:1 [Source.Replace_all (String.make length '\n')] in
      check "edited snapshots account their current line indexes" (Source.retained_bytes revised = Source.retained_bytes lines);
      check "snapshot versions leave their original reservation intact" (Source.retained_bytes flat + length * (Sys.word_size / 8) = before));

  run "dense newline indexes allocate only their final offset array" (fun () ->
      let count = 65536 in
      let text = String.make count '\n' in
      let before = Gc.allocated_bytes () in
      let source = Source.make ~uri:"dense.grd" ~version:0 text in
      let allocated = Gc.allocated_bytes () -. before in
      (* Allow one extra array's worth for constant/runtime bookkeeping;
         either former per-newline list alone exceeded this bound. *)
      check "line indexing has no proportional list or reverse-list transient"
        (allocated < float_of_int (2 * (count + 1) * (Sys.word_size / 8) + 8192));
      check "the trailing newline still creates an empty final line"
        (Source.position source count = {line = count; character = 0}
         && Source.offset source {line = count; character = 0} = count
         && Source.line source count = "");
      check "all intermediate empty lines retain their offsets"
        (Source.position source 12345 = {line = 12345; character = 0}));

  run "UTF-8 rejection keeps byte and line diagnostics without building a newline list" (fun () ->
      refused_with "invalid byte after an ASCII line" "invalid UTF-8 at byte 5 (line 2, byte column 3)" (fun () ->
          Source.make ~uri:"invalid.grd" ~version:0 "ok\nab\255");
      refused_with "invalid byte after Unicode lines" "invalid UTF-8 at byte 8 (line 3, byte column 1)" (fun () ->
          Source.make ~uri:"invalid.grd" ~version:0 "α\n😀\n\255"));

  run "ranges are ordered by URI, version, extent and, last, the text of distinct snapshots" (fun () ->
      let source ?(uri = "a.grd") ?(version = 0) text = Source.make ~uri ~version text in
      let range snapshot start stop = Source.range snapshot start stop in
      let one = source "abcdef" in
      check "a range equals itself and another range of the same snapshot and extent"
        (Source.compare_range (range one 1 3) (range one 1 3) = 0);
      let order = [range (source ~uri:"a.grd" ~version:1 "zzzzzz") 0 1; range (source ~uri:"b.grd" ~version:0 "aaaaaa") 0 1;
                   range (source ~uri:"a.grd" ~version:1 "zzzzzz") 0 2; range (source ~uri:"a.grd" ~version:1 "zzzzzz") 1 2;
                   range (source ~uri:"a.grd" ~version:1 "zzzzzzz") 1 2] in
      check "the URI decides before the version, the version before the start, the start before the stop"
        (Source.compare_range (List.nth order 0) (List.nth order 1) < 0
         && Source.compare_range (List.nth order 0) (List.nth order 2) < 0
         && Source.compare_range (List.nth order 2) (List.nth order 3) < 0);
      check "distinct snapshots that agree on all else are ordered by their text"
        (Source.compare_range (List.nth order 3) (List.nth order 4) < 0
         && Source.compare_range (List.nth order 4) (List.nth order 3) > 0);
      let long = String.make 1_000_000 'x' in
      let first = source long and second = source (long ^ "y") in
      let before = Gc.allocated_bytes () in
      check "a range of one snapshot is compared with itself without reading its text"
        (Source.compare_range (range first 0 1) (range first 0 1) = 0 && Source.compare_range (range second 0 1) (range second 1 2) < 0);
      check "comparing allocates nothing proportional to the text" (Gc.allocated_bytes () -. before < 10_000.));

  run "UTF-8 and UTF-16 coordinates" (fun () ->
      let source = Source.make ~uri:"test.grd" ~version:7 "α😀x\r\nnext\n" in
      check "snapshot identity" (Source.uri source = "test.grd" && Source.version source = 7);
      List.iter (fun (byte, line, character) ->
          let p : Source.position = {line; character} in
          check (Printf.sprintf "position of byte %d" byte) (Source.position source byte = p);
          check (Printf.sprintf "offset of %d:%d" line character) (Source.offset source p = byte))
        [0,0,0; 2,0,1; 6,0,3; 7,0,4; 9,1,0; 13,1,4; 14,2,0];
      check "CRLF stripped" (Source.line source 0 = "α😀x");
      invalid_with "inside surrogate" "Source.offset: position inside a surrogate pair" (fun () ->
          Source.offset source {line=0; character=2});
      invalid_with "inside UTF-8" "Source: offset is not a UTF-8 character boundary" (fun () -> Source.range source 1 2);
      check_eq "a column beyond the line clamps to its end" ~show:string_of_int 7
        (Source.offset source {line=0; character=5});
      check_eq "clamping stops before a line ending" ~show:string_of_int 13
        (Source.offset source {line=1; character=99});
      invalid_with "nonexistent line" "Source: nonexistent line" (fun () -> Source.offset source {line=3; character=0});
      refused_with "invalid UTF-8 is a refusal of the reader's input, not a defect" "invalid UTF-8 at byte 0 (line 1, byte column 1)" (fun () -> Source.make ~uri:"x" ~version:0 "\255"));
  run "repeated positions on a long Unicode line stay exact" (fun () ->
      let text = String.make 100000 'a' ^ "😀" ^ String.make 100000 'b' in
      let source = Source.make ~uri:"long.grd" ~version:1 text in
      let position : Source.position = {line = 0; character = 200002} in
      let correct = ref true in
      for _ = 1 to 600 do
        if Source.position source (String.length text) <> position
           || Source.offset source position <> String.length text then correct := false
      done;
      check "repeated UTF-16 and byte conversions agree" !correct;
      List.iter (fun (byte, character) ->
          let position : Source.position = {line = 0; character} in
          check "checkpoints preserve Unicode boundaries"
            (Source.position source byte = position && Source.offset source position = byte))
        [0, 0; 99999, 99999; 100000, 100000; 100004, 100002; 200004, 200002];
      invalid_with "a long line still rejects a position inside a surrogate pair"
        "Source.offset: position inside a surrogate pair" (fun () -> Source.offset source {line = 0; character = 100001});
      let changed = Source.change source ~version:2 [Source.Replace_all ("😀" ^ String.make 200000 'a')] in
      check "a new snapshot has its own index"
        (Source.position changed 100000 = {line = 0; character = 99998}
         && Source.position source 100000 = {line = 0; character = 100000}));

  run "long mixed-width lines map correctly around every scalar" (fun () ->
      let source = Source.make ~uri:"mixed.grd" ~version:1 (String.concat "" (List.init 4000 (fun _ -> "a😀α"))) in
      let correct = ref true in
      for index = 3999 downto 0 do
        List.iter (fun (bytes, units) ->
            let byte = 7 * index + bytes in
            let position : Source.position = {line = 0; character = 4 * index + units} in
            if Source.position source byte <> position || Source.offset source position <> byte then correct := false)
          [0, 0; 1, 1; 5, 3; 7, 4]
      done;
      check "all sampled byte and UTF-16 boundaries agree" !correct);

  run "long-line indexes are safe across domains" (fun () ->
      let source = Source.make ~uri:"domains.grd" ~version:1 (String.concat "" (List.init 4000 (fun _ -> "a😀α"))) in
      let check_locations () =
        let valid = ref true in
        for index = 0 to 3999 do
          let position : Source.position = {line = 0; character = 4 * index + 3} in
          if Source.position source (7 * index + 5) <> position
             || Source.offset source position <> 7 * index + 5 then valid := false
        done;
        !valid in
      let first = Domain.spawn check_locations and second = Domain.spawn check_locations in
      let first = Domain.join first and second = Domain.join second in
      check "concurrent queries keep the same coordinates" (first && second));

  run "an early position does not index an entire long line" (fun () ->
      let source = Source.make ~uri:"early.grd" ~version:1 (String.make 5000000 'x') in
      let before = Gc.allocated_bytes () in
      let position = Source.position source 2048 in
      let allocated = Gc.allocated_bytes () -. before in
      check "the early position is exact" (position = {line = 0; character = 2048});
      check "the remaining line is not indexed eagerly" (allocated < 300000.));

  run "position checkpoints do not retain source snapshots" (fun () ->
      let owner =
        let source = Source.make ~uri:"weak.grd" ~version:1 (String.make 10000 'x') in
        ignore (Source.position source 10000);
        let owner = Weak.create 1 in
        Weak.set owner 0 (Some source);
        owner in
      Gc.full_major ();
      Gc.full_major ();
      check "a cached line does not keep its source alive" (Weak.get owner 0 = None));

  run "a lone carriage return ends a line, as the lexer and LSP have it" (fun () ->
      let source = Source.make ~uri:"cr.grd" ~version:0 "a\rb\r\nc\r" in
      List.iter (fun (byte, line, character) ->
          let p : Source.position = {line; character} in
          check (Printf.sprintf "position of byte %d" byte) (Source.position source byte = p);
          check (Printf.sprintf "offset of %d:%d" line character) (Source.offset source p = byte))
        [0,0,0; 1,0,1; 2,1,0; 3,1,1; 5,2,0; 6,2,1; 7,3,0];
      check "lines exclude their endings"
        (List.map (Source.line source) [0; 1; 2; 3] = ["a"; "b"; "c"; ""]);
      refused_with "invalid UTF-8 is located by the same lines" "invalid UTF-8 at byte 4 (line 3, byte column 1)" (fun () ->
          Source.make ~uri:"cr.grd" ~version:0 "a\rb\r\255");
      let position line character = {Source.line; character} in
      let apart = Source.make ~uri:"cr.grd" ~version:0 "a\rX\nb" in
      let joined = Source.change apart ~version:1 [Source.Replace {start = position 1 0; stop = position 1 1; text = ""}] in
      check "an edit that leaves CR before LF makes one ending"
        (Source.text joined = "a\r\nb" && Source.position joined 3 = position 1 0 && Source.line joined 0 = "a");
      let parted = Source.change source ~version:1 [Source.Replace {start = position 3 0; stop = position 3 0; text = "\n"}] in
      check "a line feed inserted after a lone CR joins its ending"
        (Source.text parted = "a\rb\r\nc\r\n" && Source.position parted 8 = position 3 0
         && Source.line parted 2 = "c"));

  run "edits are sequential, atomic and bounded" (fun () ->
      let original = Source.make ~uri:"text.grd" ~version:1 "α😀\r\nnext" in
      let position line character = {Source.line; character} in
      let replace start stop text = Source.Replace {start; stop; text} in
      let revised = Source.change original ~version:2 [
          replace (position 0 1) (position 0 3) "x\ny";
          replace (position 1 0) (position 1 1) "z"] in
      check_eq "later edits address the lines earlier ones made" ~show:Fun.id "αx\nz\r\nnext" (Source.text revised);
      check_eq "the original snapshot is retained" ~show:Fun.id "α😀\r\nnext" (Source.text original);
      invalid_with "an edit inside a surrogate pair" "Source.offset: position inside a surrogate pair" (fun () ->
          Source.change original ~version:2 [ replace (position 0 2) (position 0 3) "x" ]);
      invalid_with "an old version" "Source.change: version must increase" (fun () -> Source.change original ~version:1 []);
      invalid_with "an intermediate text over the limit" "Source.change: document byte limit exceeded" (fun () ->
          Source.change ~max_bytes:12 original ~version:2 [ Replace_all (String.make 13 'a'); Replace_all "small" ]));

  run "ranged edits agree with rebuilding the whole text" (fun () ->
      (* A reference model: splice the text directly and rebuild the snapshot. *)
      let state = ref 0x2545F491 in
      let random bound = state := (!state * 1103515245 + 12345) land 0x3FFFFFFF; !state mod bound in
      let pieces = [| "a"; "b"; "\n"; "\r\n"; "\r"; "α"; "😀"; "xy"; "" |] in
      let fragment () = String.concat "" (List.init (random 6) (fun _ -> pieces.(random (Array.length pieces)))) in
      let position source =
        let byte = ref (random (String.length (Source.text source) + 1)) in
        while (try ignore (Source.position source !byte); false with Invalid_argument _ -> true) do decr byte done;
        Source.position source !byte in
      for trial = 1 to 200 do
        let original = Source.make ~uri:"model.grd" ~version:0 (String.concat "" (List.init 20 (fun _ -> fragment ()))) in
        let model = ref original and changes = ref [] in
        for _ = 1 to 1 + random 12 do
          let a = position !model and b = position !model in
          let first = Source.offset !model a and last = Source.offset !model b in
          let (start, first), (stop, last) = if first <= last then (a, first), (b, last) else (b, last), (a, first) in
          (* Occasional long insertions outgrow both gaps. *)
          let text = if random 8 = 0 then String.concat "" (List.init 1500 (fun _ -> fragment ())) else fragment () in
          let whole = Source.text !model in
          model := Source.make ~uri:"model.grd" ~version:0
              (String.sub whole 0 first ^ text ^ String.sub whole last (String.length whole - last));
          changes := Source.Replace {start; stop; text} :: !changes
        done;
        let changed = Source.change original ~version:trial (List.rev !changes) in
        check_eq (Printf.sprintf "edited text of trial %d" trial) ~show:Fun.id (Source.text !model) (Source.text changed);
        for _ = 1 to 200 do
          let byte = random (String.length (Source.text changed) + 1) in
          match Source.position !model byte with
          | expected -> check (Printf.sprintf "line table agrees at byte %d of trial %d" byte trial) (Source.position changed byte = expected)
          | exception Invalid_argument _ -> ()
        done
      done);

  run "diagnostics retain source and causes" (fun () ->
      let source = Source.make ~uri:"Example.grd" ~version:3 "fun broken" in
      match Theory.execute_source (Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "SourceTest")) source with
      | Ok _ -> check "malformed command rejected" false
      | Error diagnostic ->
          check "stable code" ((Diagnostic.code_name diagnostic.code) = "parse.expected");
          check "version" (Source.version diagnostic.primary.source = 3);
          check "source excerpt" (diagnostic.primary.start = String.length (Source.text source));
          check "rendered location" (String.starts_with ~prefix:"Example.grd:1:11:" (Diagnostic.to_string diagnostic));
          check_eq "failures beneath a declaration become diagnostics" ~show:Fun.id "bad input"
            (match Diagnostic.protect ~code:(Diagnostic.code_of_name "x") ~phase:Diagnostic.Declaration (Source.whole source)
                     (fun () -> Refusal.refuse "bad input") with
             | Ok () -> "no diagnostic" | Error diagnostic -> diagnostic.message);
          let located = Diagnostic.error ~code:(Diagnostic.code_of_name "located") ~phase:Diagnostic.Declaration (Source.range source 4 10) "here" in
          check "a located rejection is returned unchanged"
            (match Diagnostic.protect ~code:(Diagnostic.code_of_name "x") ~phase:Diagnostic.Declaration (Source.whole source)
                     (fun () -> raise (Diagnostic.Rejected located)) with
             | Error diagnostic -> diagnostic == located | Ok () -> false);
          invalid_with "an invalid argument is a defect, not rejected input" "index out of bounds"
            (fun () -> Diagnostic.protect ~code:(Diagnostic.code_of_name "x") ~phase:Diagnostic.Declaration (Source.whole source)
                     (fun () -> invalid_arg "index out of bounds"));
          let cause = Diagnostic.error ~code:(Diagnostic.code_of_name "inner") ~phase:Diagnostic.Elaboration (Source.range source 4 10) "inner reason" in
          let outer = {(Diagnostic.error ~code:(Diagnostic.code_of_name "outer") ~phase:Diagnostic.Declaration (Source.whole source) "outer reason")
                       with causes = [cause]} in
          check_eq "causes are rendered" ~show:Fun.id
            "Example.grd:1:1: outer reason [outer]\n  fun broken\n  Caused by: Example.grd:1:5: inner reason [inner]\n    fun broken\n"
            (Diagnostic.to_string outer);
          check "ANSI colour is confined to the optional terminal renderer"
            (contains (Format.asprintf "%a" (Diagnostic.pp_pretty ~uri:Fun.id ~color:true) cause) "\027[31merror\027[0m"
             && not (contains (Diagnostic.to_string cause) "\027["));
          let marked = Source.make ~uri:"Marked.grd" ~version:1 "lemma x̄ ∘ bad" in
          let carets first last =
            let rendered = Format.asprintf "%a" (Diagnostic.pp_pretty ~uri:Fun.id ~color:false)
                (Diagnostic.error ~code:(Diagnostic.code_of_name "marked") ~phase:Diagnostic.Elaboration
                   (Source.range marked first last) "here") in
            List.find (fun line -> String.contains line '^') (String.split_on_char '\n' rendered) in
          let bad = String.length "lemma x̄ ∘ " in
          check_eq "a caret after a combining mark stands under its character, the mark taking no column" ~show:Fun.id
            "   |           ^^^" (carets bad (bad + 3));
          check_eq "a marked letter is one caret wide" ~show:Fun.id
            "   |       ^" (carets 6 (6 + String.length "x̄"));
          check "unexpected exceptions escape adapter"
            (try ignore (Diagnostic.protect ~code:(Diagnostic.code_of_name "x") ~phase:Diagnostic.Internal
                (Source.whole source) (fun () -> raise Exit)); false with Exit -> true));
  run "elaboration retains the offending argument in the original document" (fun () ->
      let source = Source.make ~uri:"Unicode.grd" ~version:12 "// α😀\r\nlemma bad: shows Suc ⊤ = Zero" in
      let start = Source.offset source {line = 1; character = 17} in
      let input = Source.range source start (String.length (Source.text source)) in
      match Parser.parse_prop_range (Environment.syntax environment) input with
      | Ok _ -> check "ill-typed term rejected" false
      | Error diagnostic ->
          check "application error" ((Diagnostic.code_name diagnostic.code) = "elaboration.application");
          check "snapshot preserved" (diagnostic.primary.source == source);
          check "argument selected" (Source.slice diagnostic.primary = "⊤");
          check "types available to editor" (List.exists (function
              | Diagnostic.Expected_actual {expected = "nat"; actual = "prop"} -> true | _ -> false) diagnostic.details);
          check "function has a related location" (List.exists (fun (related : Diagnostic.related) ->
              Source.slice related.range = "Suc" && related.range.source == source) diagnostic.related));

  run "declaration errors point inside the real theory source" (fun () ->
      let source = Source.make ~uri:"Broken.grd" ~version:8
          "theory Broken where\ndef bad : nat → nat where bad n = Suc ⊤\n" in
      let initial = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "Broken") in
      let result = match parse_theory source with
        | Error diagnostic -> Error diagnostic
        | Ok document -> Theory_document.check initial document in
      match result with
      | Ok _ -> check "bad definition rejected" false
      | Error diagnostic ->
          check "definition argument selected" (Source.slice diagnostic.primary = "⊤");
          check "real URI and version" (diagnostic.primary.source == source));
  run "ranges and diagnostics are equal as structural equality has it, without reading their snapshots" (fun () ->
      (* A snapshot whose line index alone has a million entries: structural
         equality walks its text and index for every range it compares. *)
      let text = String.make 1_000_000 '\n' in
      let source = Source.make ~uri:"Large.grd" ~version:0 text in
      let twin = Source.make ~uri:"Large.grd" ~version:0 text in
      let range = Source.range in
      check "one interval of one snapshot" (Source.equal_range (range source 1 2) (range source 1 2));
      check "another interval" (not (Source.equal_range (range source 1 2) (range source 1 3)));
      check "an equal snapshot loaded apart is another snapshot, as structural equality has it"
        (not (Source.equal_range (range source 1 2) (range twin 1 2)) && range source 1 2 <> range twin 1 2);
      let diagnostic ?(message = "unresolved") ?(related = 2) ?(candidate = 4) ?(edit = 6) ?(cause = "cause") snapshot =
        let warning = Diagnostic.warning ~code:Documentation_link ~phase:Declaration in
        {(warning (range snapshot 0 1) message) with
         related = [{range = range snapshot related (related + 1); message = "related"}];
         details = [Candidates ["x", Some (range snapshot candidate (candidate + 1))]; Explanation "why"];
         suggestions = [{title = "fix"; edits = [{range = range snapshot edit (edit + 1); replacement = "y"}]}];
         causes = [warning (range snapshot 8 9) cause]} in
      let base = diagnostic source in
      List.iter (fun (label, other) ->
          check (label ^ ": the same verdict as structural equality")
            (Diagnostic.equal base other = (base = other))) [
        "built apart", diagnostic source;
        "another message", diagnostic ~message:"other" source;
        "another related location", diagnostic ~related:3 source;
        "another candidate location", diagnostic ~candidate:5 source;
        "another edit", diagnostic ~edit:7 source;
        "another cause", diagnostic ~cause:"other" source;
        "an equal snapshot loaded apart", diagnostic twin];
      check "a diagnostic is equal to a copy built apart" (Diagnostic.equal base (diagnostic source));
      check "a changed cause is seen" (not (Diagnostic.equal base (diagnostic ~cause:"other" source)));
      (* The warnings of a large theory, built apart, as relinking rebuilds
         them: each comparison costs the diagnostic's own fields. *)
      let warnings () = List.init 20_000 (fun _ -> diagnostic source) in
      check "many warnings over one large snapshot compare equal"
        (List.equal Diagnostic.equal (warnings ()) (warnings ())));

  run "cancelled elaboration is not an ordinary input error" (fun () ->
      let source = Source.make ~uri:"Cancel.grd" ~version:0 "p ⇒ p" in
      check "cancellation propagates" (try
          ignore (Parser.parse_prop_range ~cancelled:(fun () -> true) (Environment.syntax environment) (Source.whole source));
          false
        with Control_exception.Cancelled -> true));
  finish ()
