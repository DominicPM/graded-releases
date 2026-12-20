(** Untrusted transport data is bounded and decoded without OCaml object input. *)
open Graded_wire
open Check

let bad_json label text =
  check label (try ignore (Json.parse text); false with Json.Error _ -> true)

let bad_frame label text =
  check label (try
      let decoder = Framing.create () in
      ignore (Framing.feed decoder text); Framing.finish decoder; false
    with Framing.Error _ -> true)

let () =
  run "JSON Unicode, numbers and structure" (fun () ->
      let text = "{\"value\":\"α\\ud83d\\ude00\",\"id\":9007199254740993,\"data\":[null,true,false,-1.25e+3]}" in
      let value = Json.parse text in
      check "Unicode escapes decoded" (Json.member "value" value = Json.String "α😀");
      check "large ID spelling retained" (Json.member "id" value = Json.Number "9007199254740993");
      check "semantic round trip" (Json.parse (Json.encode value) = value);
      List.iter (bad_json "malformed JSON")
        [""; "01"; "+1"; "1."; "1e"; "-.1"; "NaN"; "[1,]"; "{\"x\":1,}";
         "null true"; "{\"x\":1,\"x\":2}"; "\"\\ud800\""; "\"\\udc00\"";
         "\"\\ud800\\u0041\""; "\"\001\""; "\"\255\""; "\"\\q\""];
      check "nesting budget" (try ignore (Json.parse ~max_depth:1 "[[[]]]"); false with Json.Error _ -> true);
      check "node budget" (try ignore (Json.parse ~max_nodes:2 "[1,2]"); false with Json.Error _ -> true);
      check "input budget" (try ignore (Json.parse ~max_bytes:2 "null"); false with Json.Error _ -> true);
      check "output budget" (try ignore (Json.encode ~max_bytes:2 Json.Null); false with Json.Unencodable _ -> true);
      let text = String.init 256 Char.chr |> String.map (fun c -> if Char.code c >= 0x80 then 'z' else c) in
      let text = String.concat "αβ" [text; String.make 5000 'q'; text] in
      check_eq "escaped and plain runs round trip" ~show:Fun.id text
        (Json.as_string (Json.parse (Json.encode (Json.String text))));
      check_eq "escapes are spelled compactly" ~show:Fun.id {|"a\"b\\c\nd\u0001e"|}
        (Json.encode (Json.String "a\"b\\c\nd\001e"));
      check_eq "the byte limit counts the whole encoding" ~show:Fun.id {|"abc"|} (Json.encode ~max_bytes:5 (Json.String "abc"));
      check "one byte over the limit" (try ignore (Json.encode ~max_bytes:4 (Json.String "abc")); false with Json.Unencodable _ -> true);
      check "encoder rejects arbitrary number spelling"
        (try ignore (Json.encode (Json.Number "0);evil")); false with Json.Unencodable _ -> true));

  run "encoded sizes validate without allocating a payload copy" (fun () ->
      let values = [Json.Null; Json.String "α\"\\\n";
                    Json.Object ["escaped", Json.Array [Json.String "\001"; Json.Number "-1.25e+3"]]] in
      List.iter (fun value ->
          let length = String.length (Json.encode value) in
          check_eq "the counter agrees with the wire bytes" ~show:string_of_int length (Json.encoded_size value);
          check "the exact limit succeeds" (Json.encoded_size ~max_bytes:length value = length);
          check "the counter refuses one byte below the exact limit"
            (try ignore (Json.encoded_size ~max_bytes:(length - 1) value); false with Json.Unencodable _ -> true)) values;
      let large = Json.String (String.make (4 * 1024 * 1024) 'x') in
      let before = Gc.allocated_bytes () in
      ignore (Json.encoded_size ~max_bytes:(5 * 1024 * 1024) large);
      check "counting does not allocate a second multi-megabyte string" (Gc.allocated_bytes () -. before < 100000.));

  run "resident JSON storage differs from wire size and has independent bounds" (fun () ->
      let many = Json.Array (List.init 5000 (fun index -> Json.integer (index mod 10))) in
      let wire = Json.encoded_size many in
      let bytes = Json.retained_bytes ~max_bytes:(1024 * 1024) many in
      check "short numeric values own substantially more storage than their encoding" (bytes > 20 * wire);
      check "the exact resident allowance succeeds" (Json.retained_bytes ~max_bytes:bytes many = bytes);
      check "one byte below the resident allowance refuses"
        (try ignore (Json.retained_bytes ~max_bytes:(bytes - 1) many); false with Json.Unencodable _ -> true);
      check "resident traversal has an independent depth limit"
        (try ignore (Json.retained_bytes ~max_depth:1 ~max_bytes:1000000 (Json.Array [many])); false with Json.Unencodable _ -> true);
      let calls = ref 0 in
      let stopped = try
          ignore (Json.retained_bytes ~max_bytes:1000000 ~poll:(fun () -> incr calls; if !calls = 100 then raise Exit) many);
          false
        with Exit -> true in
      check "caller cancellation stops traversal without being reclassified" (stopped && !calls = 100);
      let large = Json.String (String.make (4 * 1024 * 1024) 'x') in
      let before = Gc.allocated_bytes () in
      ignore (Json.retained_bytes ~max_bytes:(5 * 1024 * 1024) large);
      check "storage measurement does not copy large strings" (Gc.allocated_bytes () -. before < 100000.));

  run "a value of the wrong shape is reported at its path" (fun () ->
      let value = Json.parse {|{"params":{"textDocument":{"uri":7}},"items":[1,"two"]}|} in
      let failure decode = match decode value with
        | _ -> "decoded"
        | exception Json.Schema {path; message} -> Json.schema_message path message in
      check_eq "members lead to the value" ~show:Fun.id "params.textDocument.uri: expected a string"
        (failure (Json.field "params" (Json.field "textDocument" (Json.field "uri" Json.as_string))));
      check_eq "elements are indexed" ~show:Fun.id "items[1]: expected an integer"
        (failure (Json.field "items" (Json.elements Json.as_integer)));
      check_eq "a missing member is named" ~show:Fun.id "params: missing object member position"
        (failure (Json.field "params" (Json.member "position")));
      check_eq "codecs report paths too" ~show:Fun.id "[1][0]: expected an integer"
        (match (Codec.list (Codec.pair Codec.integer Codec.string)).decode (Json.parse {|[[1,"a"],["b","c"]]|}) with
         | _ -> "decoded"
         | exception Json.Schema {path; message} -> Json.schema_message path message);
      check "only canonical integers" (List.for_all (fun spelling ->
          match Json.as_integer (Json.Number spelling) with _ -> false | exception Json.Schema _ -> true)
          ["-0"; "01"; "1.0"; "1e3"; "99999999999999999999"]);
      check "a schema failure is not a parse failure"
        (match Json.as_string Json.Null with _ -> false | exception Json.Error _ -> false | exception Json.Schema _ -> true));

  run "framing across every split point" (fun () ->
      let bodies = ["α😀"; ""; "{\"value\":true}"] in
      let bytes = String.concat "" (List.map Framing.encode bodies) in
      for split = 0 to String.length bytes do
        let decoder = Framing.create () in
        let left = Framing.feed decoder (String.sub bytes 0 split) in
        let right = Framing.feed decoder (String.sub bytes split (String.length bytes - split)) in
        Framing.finish decoder;
        check (Printf.sprintf "chunks split at byte %d preserve messages" split) (left @ right = bodies)
      done;
      let decoder = Framing.create () in
      let messages = ref [] in
      String.iter (fun byte -> messages := !messages @ Framing.feed decoder (String.make 1 byte)) bytes;
      Framing.finish decoder;
      check "one byte at a time" (!messages = bodies);
      let large = String.make 300_000 'b' in
      let decoder = Framing.create () in
      check_eq "a large body in one chunk" ~show:(fun bodies -> string_of_int (List.length bodies)) [large; "x"]
        (Framing.feed decoder (Framing.encode large ^ Framing.encode "x")));

  run "framing rejects ambiguity and truncation" (fun () ->
      List.iter (bad_frame "malformed frame")
        ["Content-Length: 1\r\nContent-Length: 1\r\n\r\nx";
         "Content-Length: -1\r\n\r\n"; "Content-Length: 0x10\r\n\r\n";
         "Content-Length: 999999999999999999999\r\n\r\n";
         "Other: 3\r\n\r\nabc"; "Content-Length: 3\n\nabc";
         "Content-Length: 2\r\n\r\nx"; "Content-Length: 0\r\nOther: \001\r\n\r\n"];
      let poisoned = Framing.create () in
      (try ignore (Framing.feed poisoned "Other: 0\r\n\r\n") with Framing.Error _ -> ());
      check "malformed connection cannot resume" (try
          ignore (Framing.feed poisoned ""); false with Framing.Error _ -> true);
      check "body limit before payload" (try
          ignore (Framing.feed (Framing.create ~max_body:3 ()) "Content-Length: 4\r\n\r\n");
          false with Framing.Error _ -> true);
      check "header limit" (try
          ignore (Framing.feed (Framing.create ~max_header:4 ()) "AAAAA");
          false with Framing.Error _ -> true));

  run "framing names each failure" (fun () ->
      let failure ?max_header ?max_body chunks =
        let decoder = Framing.create ?max_header ?max_body () in
        match List.iter (fun chunk -> ignore (Framing.feed decoder chunk)) chunks; Framing.finish decoder with
        | () -> "accepted"
        | exception Framing.Error message -> message in
      List.iter (fun (label, expected, chunks) -> check_eq label ~show:Fun.id expected (failure chunks))
        ["a duplicate length", "duplicate Content-Length header",
         ["Content-Length: 1\r\ncontent-length: 1\r\n\r\nx"];
         "no length", "missing Content-Length header", ["Content-Type: json\r\n\r\n"];
         "a field without a colon", "malformed header field", ["Content-Length 1\r\n\r\nx"];
         "a bare line feed", "header requires CRLF", ["Content-Length: 1\n\r\n\r\nx"];
         "a control character", "header fields must contain printable ASCII", ["Content-Length: 1\r\nX: \001\r\n\r\nx"];
         "a signed length", "invalid Content-Length", ["Content-Length: +1\r\n\r\nx"];
         "an empty length", "invalid Content-Length", ["Content-Length:\r\n\r\n"];
         "a truncated header", "truncated frame", ["Content-Length: 1\r\n"];
         "a truncated body", "truncated frame", ["Content-Length: 4\r\n\r\nab"]];
      check_eq "a body over the limit" ~show:Fun.id "frame body limit exceeded"
        (failure ~max_body:3 ["Content-Length: 4\r\n\r\n"]);
      check_eq "a body at the limit" ~show:Fun.id "accepted" (failure ~max_body:3 ["Content-Length: 3\r\n\r\nabc"]);
      let header = "Content-Length: 1\r\n\r\n" in
      check_eq "a header at the limit" ~show:Fun.id "accepted"
        (failure ~max_header:(String.length header) [header ^ "x"]);
      check_eq "a header one byte over" ~show:Fun.id "frame header limit exceeded"
        (failure ~max_header:(String.length header - 1) [header ^ "x"]);
      check_eq "names are case-insensitive and values trimmed" ~show:(String.concat ",") ["x"]
        (Framing.feed (Framing.create ()) "cOnTeNt-LeNgTh:  1 \r\n\r\nx");
      let poisoned = Framing.create () in
      (try ignore (Framing.feed poisoned "Content-Length: x\r\n\r\n") with Framing.Error _ -> ());
      check_eq "a failed decoder cannot finish" ~show:Fun.id "decoder is unusable after a malformed frame"
        (match Framing.finish poisoned with () -> "finished" | exception Framing.Error message -> message);
      invalid_with "a header limit below a delimiter" "framing: invalid limits"
        (fun () -> Framing.create ~max_header:3 ());
      invalid_with "a negative body limit" "framing: invalid limits" (fun () -> Framing.create ~max_body:(-1) ()));

  run "an oversized body is skipped, and the stream continues" (fun () ->
      let skipped = ref [] in
      let decoder = Framing.create ~max_body:4 ~on_oversized:(fun size -> skipped := size :: !skipped) () in
      let stream = Framing.encode "small" ^ Framing.encode "ok" ^ Framing.encode (String.make 10 'z') ^ Framing.encode "end" in
      let received = ref [] in
      String.iter (fun byte -> received := !received @ Framing.feed decoder (String.make 1 byte)) stream;
      Framing.finish decoder;
      check_eq "the bodies within the limit arrive" ~show:(String.concat ",") ["ok"; "end"] !received;
      check_eq "each skipped body is reported once, by size" ~show:(fun sizes -> String.concat "," (List.map string_of_int sizes))
        [10; 5] !skipped;
      let decoder = Framing.create ~max_body:1 ~on_oversized:ignore () in
      ignore (Framing.feed decoder "Content-Length: 5\r\n\r\nab");
      check_eq "a stream ending inside a skipped body is truncated" ~show:Fun.id "truncated frame"
        (match Framing.finish decoder with () -> "finished" | exception Framing.Error message -> message));

  run "JSON limits, encoding and members" (fun () ->
      let unencodable value = match Json.encode value with
        | text -> "encoded " ^ text | exception Json.Unencodable message -> message in
      let rejected value = not (String.starts_with ~prefix:"encoded" (unencodable value)) in
      let nested = Json.Array [Json.Array [Json.Array []]] in
      check "the encoder's depth limit is the parser's"
        (Json.parse ~max_depth:2 (Json.encode ~max_depth:2 nested) = nested
         && (match Json.encode ~max_depth:1 nested with _ -> false | exception Json.Unencodable _ -> true));
      check "invalid UTF-8 is not written" (rejected (Json.String "\255"));
      check "a repeated member name is not written" (rejected (Json.Object ["x", Json.Null; "x", Json.Null]));
      List.iter (fun spelling ->
          check ("a spelling that is not a JSON number is not written: " ^ spelling) (rejected (Json.Number spelling)))
        ["1."; "-"; "1e"; "01"; " 1"];
      check "the parser's error carries an offset"
        (match Json.parse "[1, x]" with _ -> false | exception Json.Error {offset; _} -> offset = 4);
      let schema decode = match decode () with
        | _ -> "decoded" | exception Json.Schema {path; message} -> Json.schema_message path message in
      let value = Json.parse {|{"a":[true],"b":"text"}|} in
      check_eq "a member of a non-object" ~show:Fun.id "expected an object"
        (schema (fun () -> Json.member "x" (Json.String "s")));
      check_eq "elements of a non-array" ~show:Fun.id "b: expected an array"
        (schema (fun () -> Json.field "b" (Json.elements Json.as_integer) value));
      check_eq "a path segment from within" ~show:Fun.id "outer.b: expected an integer"
        (schema (fun () -> Json.within "outer" (fun () -> Json.field "b" Json.as_integer value)));
      check_eq "the integer range is native" ~show:Fun.id (string_of_int max_int)
        (string_of_int (Json.as_integer (Json.Number (string_of_int max_int))));
      check "one past the native range is refused"
        (match Json.as_integer (Json.Number "4611686018427387904") with _ -> false | exception Json.Schema _ -> true));

  run "codecs refuse what their schema does not describe" (fun () ->
      let shape = Codec.variant [
          Codec.case "left" Codec.integer (fun n -> `Left n) (function `Left n -> Some n | `Right _ -> None);
          Codec.case "right" (Codec.triple Codec.string Codec.integer Codec.string)
            (fun t -> `Right t) (function `Right t -> Some t | `Left _ -> None)] in
      let schema text = match shape.decode (Json.parse text) with
        | _ -> "decoded" | exception Json.Schema {path; message} -> Json.schema_message path message in
      check "a value round trips" (shape.decode (shape.encode (`Right ("a", 1, "b"))) = `Right ("a", 1, "b"));
      check_eq "an unknown tag" ~show:Fun.id "unknown variant tag middle" (schema {|["middle", 1]|});
      check_eq "an untagged value" ~show:Fun.id "expected a tagged variant" (schema {|[1, 2]|});
      check_eq "a payload of the wrong shape" ~show:Fun.id "[1]: expected a triple" (schema {|["right", [1, 2]]|});
      check_eq "a payload's part" ~show:Fun.id "[1][1]: expected an integer" (schema {|["right", ["a", "b", "c"]]|});
      check_eq "a pair of three" ~show:Fun.id "expected a pair"
        (match (Codec.pair Codec.integer Codec.integer).decode (Json.parse "[1,2,3]") with
         | _ -> "decoded" | exception Json.Schema {message; _} -> message);
      check_eq "a mapped value rejected by its own check" ~show:Fun.id "not positive"
        (match (Codec.map (fun n -> if n > 0 then n else Codec.reject "not positive") Fun.id Codec.integer).decode
                 (Json.parse "0") with
         | _ -> "decoded" | exception Json.Schema {message; _} -> message);
      invalid_with "duplicate tags are a defect of the schema" "codec: duplicate variant tag" (fun () ->
          Codec.variant [Codec.case "x" Codec.integer Fun.id Option.some; Codec.case "x" Codec.integer Fun.id Option.some]);
      let partial = Codec.variant [Codec.case "even" Codec.integer Fun.id (fun n -> if n mod 2 = 0 then Some n else None)] in
      invalid_with "a value no case covers is a defect of the schema" "codec: value has no matching variant"
        (fun () -> partial.encode 3));
  run "object members are decoded under their names" (fun () ->
      let failure decode = match decode () with
        | _ -> "accepted"
        | exception Json.Schema {path; message} -> Json.schema_message path message in
      let value = Json.parse {|{"line":-1,"view":"facts","flag":true,"limit":200,"text":"x"}|} in
      check_eq "a present member decodes" ~show:string_of_int (-1) (Codec.member "line" Codec.integer value);
      check_eq "an absent member is named" ~show:Fun.id "character: required, but absent"
        (failure (fun () -> Codec.member "character" Codec.integer value));
      check_eq "a member of the wrong type is named" ~show:Fun.id "text: expected an integer"
        (failure (fun () -> Codec.member "text" Codec.integer value));
      check_eq "a bounded integer states its range" ~show:Fun.id "limit: expected an integer from 1 to 100"
        (failure (fun () -> Codec.member "limit" (Codec.bounded ~minimum:1 ~maximum:100) value));
      let views = Codec.enumeration ["state", `State; "facts", `Facts] in
      check "an enumeration reads its names" (Codec.member "view" views value = `Facts);
      check_eq "an unknown name lists the others" ~show:Fun.id "text: expected one of state, facts"
        (failure (fun () -> Codec.member "text" views value));
      check_eq "an enumeration writes a value's name" ~show:(fun value -> Json.encode value) (Json.String "state") (views.encode `State);
      check "a boolean reads" (Codec.member "flag" Codec.boolean value);
      check "an optional member may be absent" (Codec.optional "missing" Codec.integer value = None);
      check_eq "a defaulted member takes its default when absent" ~show:string_of_int 7
        (Codec.defaulted "missing" Codec.integer ~default:7 value);
      invalid_with "duplicate names are a defect of the schema" "codec: duplicate enumeration name"
        (fun () -> Codec.enumeration ["a", 1; "a", 2]));

  run "host and worker share the worker protocol's limits" (fun () ->
      let limits = Limits.worker in
      (* What the host writes, as a frame, read by the worker's connection. *)
      let deliver frame =
        let path = Filename.temp_file "graded-wire" ".frame" in
        Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
            Out_channel.with_open_bin path (fun channel -> output_string channel frame);
            let connection = Graded_worker.Connection.create ~input:(open_in_bin path) ~output:(open_out_bin Filename.null) in
            Fun.protect ~finally:(fun () -> Graded_worker.Connection.close connection)
              (fun () -> Graded_worker.Connection.receive connection)) in
      (* A string of [max_bytes - 2] bytes encodes, with its quotes, to the
         largest message the protocol allows. *)
      let largest = Json.String (String.make (limits.max_bytes - 2) 'x') in
      let text = Limits.encode limits largest in
      check_eq "the largest message is the byte limit" ~show:string_of_int limits.max_bytes (String.length text);
      check "the worker accepts the largest message the host may send"
        (deliver (Framing.encode text) = largest);
      check "a message one byte longer is refused by its sender"
        (match Limits.encode limits (Json.String (String.make (limits.max_bytes - 1) 'x')) with
         | _ -> false | exception Json.Unencodable _ -> true);
      let crowded = Json.Array (List.init limits.max_nodes (fun _ -> Json.Null)) in
      check "the worker refuses more values than the limit"
        (match deliver (Framing.encode (Limits.encode limits crowded)) with
         | _ -> false | exception Graded_worker.Connection.Error _ -> true);
      check "the host's parser refuses them too"
        (match Limits.parse limits (Limits.encode limits crowded) with _ -> false | exception Json.Error _ -> true));
  run "random values read back as written, and random bytes fail only as JSON" (fun () ->
      let state = random_state [| 2026; 10; 18; 2 |] in
      let pick options = options.(Random.State.int state (Array.length options)) in
      (* Characters that need escaping, ASCII, and two- to four-byte UTF-8. *)
      let characters = [| "\""; "\\"; "/"; "\n"; "\t"; "\000"; "\031"; "a"; "Z"; " "; "é"; "∀"; "𝓑"; "\u{FFFD}" |] in
      let text () = String.concat "" (List.init (Random.State.int state 8) (fun _ -> pick characters)) in
      let digits () = String.init (1 + Random.State.int state 4) (fun _ -> Char.chr (48 + Random.State.int state 10)) in
      let number () =
        let integer = match Random.State.int state 3 with 0 -> "0" | _ -> string_of_int (1 + Random.State.int state 9) ^ digits () in
        (if Random.State.bool state then "-" else "") ^ integer
        ^ (if Random.State.bool state then "." ^ digits () else "")
        ^ (if Random.State.bool state then pick [| "e"; "E"; "e+"; "e-" |] ^ digits () else "") in
      let rec value depth =
        match Random.State.int state (if depth = 0 then 4 else 6) with
        | 0 -> Json.Null
        | 1 -> Json.Bool (Random.State.bool state)
        | 2 -> Json.Number (number ())
        | 3 -> Json.String (text ())
        | 4 -> Json.Array (List.init (Random.State.int state 4) (fun _ -> value (depth - 1)))
        | _ ->
            (* Member names are unique, as encoding requires. *)
            let names = List.sort_uniq String.compare (List.init (Random.State.int state 4) (fun _ -> text ())) in
            Json.Object (List.map (fun name -> name, value (depth - 1)) names) in
      for trial = 1 to 2_000 do
        let original = value 4 in
        let written = Json.encode original in
        match Json.parse written with
        | back ->
            check (Printf.sprintf "trial %d: %s reads back as written" trial written) (back = original);
            (* Reading chosen members builds only those, and finds what a full read does. *)
            (match back with
             | Json.Object members ->
                 let chosen = List.filteri (fun index _ -> index mod 2 = 0) (List.map fst members) @ ["absent"] in
                 check (Printf.sprintf "trial %d: the chosen members of %s" trial written)
                   (Json.members chosen written = List.filter (fun (name, _) -> List.mem name chosen) members)
             | _ -> check (Printf.sprintf "trial %d: %s has no members" trial written) (Json.members ["a"] written = []))
        | exception Json.Error {offset; message} ->
            check (Printf.sprintf "trial %d: %s is refused at byte %d: %s" trial written offset message) false
      done;
      (* Bytes drawn mostly from JSON's own alphabet, so that some parse. *)
      let alphabet = "{}[]\",:0123456789-+.eEtrufalsn \\u\n\xc3\xa9\xff\x80" in
      for trial = 1 to 5_000 do
        let bytes = String.init (Random.State.int state 24) (fun _ ->
            if Random.State.int state 8 = 0 then Char.chr (Random.State.int state 256)
            else alphabet.[Random.State.int state (String.length alphabet)]) in
        let outcome read = match read bytes with
          | _ -> None
          | exception (Json.Error error) -> Some error in
        match Json.parse bytes with
        | _ | exception Json.Error _ ->
            check (Printf.sprintf "trial %d: %S is refused alike when only members are built" trial bytes)
              (outcome (fun bytes -> Json.parse bytes) = outcome (Json.members ["a"]))
        | exception exn ->
            check (Printf.sprintf "trial %d: %S raises %s" trial bytes (Printexc.to_string exn)) false
      done);
  finish ()
