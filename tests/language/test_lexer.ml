(** Source ranges survive comments and embedded OCaml lexical boundaries. *)
open Graded
open Check

let source text = Source.make ~uri:"file:///Lex.grd" ~version:7 text

let () =
  run "heading titles are literal lines only in theory mode" (fun () ->
      let document = source "section  α: \"unclosed /* // /// ML {  \r\nsubsection\tNext\rsubsubsection Last" in
      let tokens = Lexer.scan ~headings:true ~embedded_ml:true (Source.whole document) |> Array.to_list in
      check "line endings delimit titles and whitespace is trimmed"
        (List.filter_map (fun token -> match token.Lexer.kind with Heading_title title -> Some title | _ -> None) tokens
         = ["α: \"unclosed /* // /// ML {"; "Next"; "Last"]);
      check "title ranges retain the original whitespace"
        (match tokens with _ :: token :: _ -> Source.slice token.range = "  α: \"unclosed /* // /// ML {  " | _ -> false);
      let plain = Lexer.scan (Source.whole (source "section T")) |> Array.to_list in
      check "mathematical lexing does not consume headings"
        (List.map (fun token -> token.Lexer.kind) plain = [Name "section"; Name "T"]);
      let headings text =
        Lexer.scan ~headings:true ~embedded_ml:true (Source.whole (source text)) |> Array.to_list
        |> List.filter_map (fun token -> match token.Lexer.kind with Heading_title title -> Some title | _ -> None) in
      check "a heading word inside a command is a name"
        (headings "def section : prop where section = ⊤\nlemma l:\n  shows ⊤\n  using foo.section by simp" = []);
      check "a heading word continuing a command is a name"
        (headings "def x : prop =\n  section" = []);
      check "a heading word beginning a line is a heading"
        (headings "def x : prop where x = ⊤\n  section Next" = ["Next"]));

  run "three slashes begin a documentation line that stops at its line ending" (fun () ->
      let document = source "  ///   An⠂optional value.\r\n///\n/// last\n//// rule\n// remark" in
      let tokens = Lexer.scan ~documentation:true (Source.whole document) |> Array.to_list in
      check "documentation payload excludes only the marker and line ending"
        (List.filter_map (fun token -> match token.Lexer.kind with
             | Documentation range -> Some (Source.slice range) | _ -> None) tokens
         = ["   An⠂optional value."; ""; " last"]);
      check "four slashes and two are ordinary comments" (List.length tokens = 3);
      check "the token covers the marker" (Source.slice (List.hd tokens).range = "///   An⠂optional value.");
      let tokens = Lexer.scan ~documentation:true (Source.whole (source "\"///\" /* /// ignored */ T")) in
      check "strings and block comments do not create documentation"
        (Array.to_list tokens |> List.map (fun token -> token.Lexer.kind) = [Lexer.String "///"; Name "T"]));

  run "documentation is an error where nothing can follow it" (fun () ->
      let document = source "x ∧\n  /// Inner.\ny" in
      match Lexer.scan (Source.whole document) with
      | _ -> check "rejected" false
      | exception Lexer.Error diagnostic ->
          check_eq "code" ~show:Fun.id "lex.documentation" (Diagnostic.code_name diagnostic.code);
          check_eq "the whole line" ~show:Fun.id "/// Inner." (Source.slice diagnostic.primary));

  run "Rust-style comments and direct mathematics retain locations" (fun () ->
      let document = source "/// Overview.\r\ntheory Demo where\n/* outer /* inner */ */\nlemma identity: shows ∀(x : α). x = x by refl // a proof\n" in
      let tokens = Lexer.scan ~documentation:true (Source.whole document) in
      check "documentation retained" (match tokens.(0).kind with Documentation _ -> true | _ -> false);
      let quantifier = Array.to_list tokens |> List.find (fun token -> Lexer.spelling token = "∀") in
      check "mathematics retains source identity" (quantifier.range.source == document);
      check "Unicode range intact" (Source.slice quantifier.range = "∀");
      check "CRLF positions" ((Source.position document tokens.(1).range.start).line = 1);
      check "line comments discarded" (not (Array.exists (fun token -> Lexer.spelling token = "proof") tokens)));

  run "longest symbols and documentation line comments" (fun () ->
      let tokens = Lexer.scan ~documentation:true ~symbols:(Lexer.symbols ["-"; "->"; "==>"])
          (Source.whole (source "/// A declaration.\nA.B.f β -> α ==>")) in
      check "line documentation" (match tokens.(0).kind with Documentation _ -> true | _ -> false);
      check "qualified name" (tokens.(1).kind = Name "A.B.f");
      check "arrow longest match" (tokens.(3).kind = Symbol "->");
      check "type variable" (tokens.(4).kind = Type_variable "α"));

  run "a symbol that ends as a name does is not read inside a name" (fun () ->
      let kinds text = Lexer.scan ~symbols:(Lexer.symbols ["@"; "@c"; "@abs"; "+v"]) (Source.whole (source text))
                       |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "a name continues past the symbol's last letter"
        (kinds "@card @absolute @c₁ x +vy" = [Symbol "@"; Name "card"; Symbol "@"; Name "absolute"; Symbol "@"; Name "c₁";
                                              Name "x"; Symbol "+"; Name "vy"]);
      check "the symbol is read where no name continues it"
        (kinds "@c(@abs, x +v y)" = [Symbol "@c"; Symbol "("; Symbol "@abs"; Symbol ","; Name "x"; Symbol "+v"; Name "y"; Symbol ")"]));

  run "type variables are Greek letters other than the binder" (fun () ->
      let kinds text = Lexer.scan (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "an apostrophe begins a character literal, not a type variable"
        (kinds "'a' 'α'" = [Character (Uchar.of_char 'a'); Character (Uchar.of_int 0x3B1)]);
      check "Greek letters are type variables" (kinds "α ω" = [Type_variable "α"; Type_variable "ω"]);
      check "lambda is not a type variable" (kinds "λ" = [Symbol "λ"]);
      check "subscript digits continue a type variable" (kinds "α₁ β₁₂ γ" = [Type_variable "α₁"; Type_variable "β₁₂"; Type_variable "γ"]);
      check "primes continue type variables"
        (kinds "α' β'' γ₁'" = [Type_variable "α'"; Type_variable "β''"; Type_variable "γ₁'"]
         && List.for_all Lexer.type_variable ["α'"; "β''"; "γ₁'"]);
      check "the names past ω are type variables"
        (List.for_all (fun i -> let name = Notation.type_variable i in
                         Lexer.type_variable name && kinds name = [Type_variable name]) (List.init 60 Fun.id));
      check "the names past ω are Greek letters with subscripts"
        (List.map Notation.type_variable [21; 22; 23; 44; 242] = ["ω"; "α₁"; "β₁"; "α₂"; "α₁₁"]);
      check "no name given a type variable is omicron, which looks like Latin o, or a final sigma"
        (not (List.exists (fun i -> let name = Notation.type_variable i in
                             String.starts_with ~prefix:"\u{03BF}" name || String.starts_with ~prefix:"\u{03C2}" name)
                (List.init 100 Fun.id)));
      check "omicron and a final sigma are still read as type variables"
        (kinds "\u{03BF} \u{03C2}" = [Type_variable "\u{03BF}"; Type_variable "\u{03C2}"]);
      check "Latin alpha is not a type variable" (kinds "\u{0251}" = [Symbol "\u{0251}"]);
      check "a type variable is spelled as written"
        (Array.for_all (fun token -> Lexer.spelling token = "β" && Lexer.spelled token "β")
           (Lexer.scan (Source.whole (source "β")))));

  run "a run of digits is one numeral" (fun () ->
      let kinds ?symbols text =
        Lexer.scan ?symbols:(Option.map Lexer.symbols symbols) (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "numerals, and digits inside names"
        (kinds "12 x1 007+3" = [Numeral "12"; Name "x1"; Numeral "007"; Symbol "+"; Numeral "3"]);
      check "a numeral is spelled as written"
        (Array.for_all (fun token -> Lexer.spelled token "42") (Lexer.scan (Source.whole (source "42"))));
      check "a longer symbol starting with digits is the symbol"
        (kinds ~symbols:["1ᵀ"; "0"] "1ᵀ 10 0" = [Symbol "1ᵀ"; Numeral "10"; Numeral "0"]));

  run "hexadecimal, binary and octal literals are numerals with their decimal value" (fun () ->
      let kinds ?symbols text =
        Lexer.scan ?symbols:(Option.map Lexer.symbols symbols) (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "the three radices, in either case"
        (kinds "0xFF 0XfF 0b1010 0B11 0o17 0O777"
         = [Numeral "255"; Numeral "255"; Numeral "10"; Numeral "3"; Numeral "15"; Numeral "511"]);
      check "zero and one are the numerals 0 and 1, as 0 and 1 are"
        (kinds "0x0 0x1 0b0 0b1 0o0 0o1 0x00 0x01" = List.map (fun text -> Lexer.Numeral text) ["0"; "1"; "0"; "1"; "0"; "1"; "0"; "1"]);
      check "leading zeros after the prefix are dropped" (kinds "0x00FF 0b0011" = [Numeral "255"; Numeral "3"]);
      check "a sixty-four bit value" (kinds "0xFFFFFFFFFFFFFFFF" = [Numeral "18446744073709551615"]);
      check "a value of many digits, exactly"
        (kinds ("0x1" ^ String.make 100 '0')
         = [Numeral "2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376"]);
      check "a literal's token covers its source"
        (let tokens = Lexer.scan (Source.whole (source "x 0xFF y")) in
         Source.slice tokens.(1).range = "0xFF" && tokens.(1).kind = Numeral "255" && Lexer.spelled tokens.(1) "255"));

  run "radix scanning and conversion observe cancellation" (fun () ->
      let input = Source.whole (source ("0x" ^ String.make 2000 'F')) in
      let polls = ref 0 in
      let cancelled () = incr polls; !polls >= 7 in
      let interrupted = try ignore (Lexer.scan ~cancelled input); false
        with Control_exception.Cancelled -> true in
      check "cancellation interrupts conversion after scanning the digits" (interrupted && !polls = 7);
      let budgeted = try
          ignore (Work_budget.with_limit ~steps:2 ~poll:ignore (fun () -> Lexer.scan input)); false
        with Work_budget.Exhausted -> true in
      check "conversion charges the enclosing work budget" budgeted;
      let input = Source.whole (source ("0x" ^ String.make 100000 'F')) in
      let before = Gc.allocated_bytes () in
      let at_poll = ref None in
      let cancelled () = at_poll := Some (Gc.allocated_bytes () -. before); true in
      (try ignore (Math_syntax.parse_term ~cancelled Notation.empty input) with Control_exception.Cancelled -> ());
      check "mathematical parsing checks cancellation before numeral conversion"
        (match !at_poll with Some allocated -> allocated < 100000. | None -> false);
      let stopped parse =
        try parse (); false with Control_exception.Cancelled -> true in
      check "proof text and tactic scripts forward cancellation to lexing"
        (stopped (fun () -> ignore (Proof_text.parse ~cancelled:(fun () -> true) input))
         && stopped (fun () -> ignore (Proof_script.parse ~cancelled:(fun () -> true) input))
         && stopped (fun () -> ignore (Proof_text.alternatives ~cancelled:(fun () -> true) input))));

  run "long non-numeral tokens observe cancellation" (fun () ->
      let symbol = String.make 3000 '#' in
      let cases = [
        "whitespace", String.make 3000 ' ', [], false;
        "identifier", String.make 3000 'a', [], false;
        "line comment", "//" ^ String.make 3000 'a', [], false;
        "block comment", "/*" ^ String.make 3000 'a' ^ "*/", [], false;
        "string", "\"" ^ String.make 3000 'a' ^ "\"", [], false;
        "heading", "section " ^ String.make 3000 'a', [], true;
        "symbol", symbol, [symbol], false;
        "type variable", "α" ^ String.concat "" (List.init 3000 (fun _ -> "₁")), [], false;
        "unicode escape", "\"\\u{" ^ String.make 3000 'A' ^ "}\"", [], false] in
      List.iter (fun (name, text, symbols, headings) ->
          let polls = ref 0 in
          let cancelled () = incr polls; !polls >= 2 in
          let input = Source.whole (source text) in
          let interrupted = try ignore (Lexer.scan ~headings ~symbols:(Lexer.symbols symbols) ~cancelled input); false
            with Control_exception.Cancelled -> true | Lexer.Error _ -> false in
          check (name ^ " scanning is interruptible") interrupted) cases;
      let input = Source.whole (source ("ML Tools : {" ^ String.make 3000 'a' ^ "} = {}")) in
      let polls = ref 0 in
      let interrupted = try
          ignore (Lexer.scan ~embedded_ml:true ~cancelled:(fun () -> incr polls; !polls >= 2) input); false
        with Control_exception.Cancelled -> true in
      check "embedded OCaml block scanning is interruptible" interrupted);

  run "reader cancellation callbacks preserve their own exceptions" (fun () ->
      let document = source "theory Example where" in
      let input = Source.whole document in
      let diagnostic = Diagnostic.error ~code:(Diagnostic.code_of_name "injected") ~phase:Diagnostic.Lexing input "callback failure" in
      let cancelled () = raise (Lexer.Error diagnostic) in
      let propagated action = try action (); false with Lexer.Error observed -> observed == diagnostic in
      let failure_reported = ref false in
      let long = Source.whole (source (String.make 3000 'x')) in
      let polls = ref 0 in
      let late_cancelled () = incr polls; if !polls = 1 then false else cancelled () in
      check "lexer does not report a callback exception as malformed input"
        (propagated (fun () -> ignore (Lexer.scan ~cancelled:late_cancelled ~on_failure:(fun _ -> failure_reported := true) long))
         && not !failure_reported);
      List.iter (fun (name, action) -> check (name ^ " preserves the callback exception") (propagated action))
        ["fact", (fun () -> ignore (Fact_expression.parse ~cancelled input));
         "local statement", (fun () -> ignore (Proof_statement.parse ~cancelled input));
         "proof script", (fun () -> ignore (Proof_script.parse ~cancelled input));
         "proof text", (fun () -> ignore (Proof_text.parse ~cancelled input));
         "proof alternatives", (fun () -> ignore (Proof_text.alternatives ~cancelled input));
         "theory", (fun () -> ignore (Theory_syntax.parse ~cancelled document));
         "mathematical term", (fun () -> ignore (Math_syntax.parse_term ~cancelled Notation.empty input));
         "mathematical type", (fun () -> ignore (Math_syntax.parse ~cancelled Notation.empty Math_syntax.Type input))];
      let rejected () = raise (Diagnostic.Rejected diagnostic) in
      check "nested proof readers preserve a callback's diagnostic exception"
        (try ignore (Proof_script.parse ~cancelled:rejected input); false
         with Diagnostic.Rejected observed -> observed == diagnostic);
      let alternatives = Source.whole (source "x | y") in
      check "alternative completeness callbacks preserve exceptions"
        (propagated (fun () -> ignore (Proof_text.alternatives ~complete:(fun _ -> cancelled ()) alternatives)));
      check "alternative elaboration callbacks preserve exceptions"
        (propagated (fun () -> ignore (Proof_text.alternatives ~complete:(fun _ -> true)
                                        ~elaborates:(fun _ -> cancelled ()) alternatives))));

  run "radix literals with long zero prefixes use bounded space" (fun () ->
      let text = "0x" ^ String.make 200000 '0' ^ "F" in
      let input = Source.whole (source text) in
      let before = Gc.allocated_bytes () in
      let tokens = Lexer.scan input in
      let allocated = Gc.allocated_bytes () -. before in
      check "the significant digit has the correct value"
        (Array.length tokens = 1 && tokens.(0).kind = Lexer.Numeral "15");
      check "discarded zero prefixes do not allocate a proportional conversion array" (allocated < 1_000_000.));

  run "the radix prefixes change no other lexing" (fun () ->
      let kinds ?symbols text =
        Lexer.scan ?symbols:(Option.map Lexer.symbols symbols) (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "identifiers containing them are names" (kinds "x0b x0 b0x0 x0xFF" = [Name "x0b"; Name "x0"; Name "b0x0"; Name "x0xFF"]);
      check "a zero before a name is a numeral and a name"
        (kinds "0 x 0 b 0x 0b 0o 0xg 0ba" = [Numeral "0"; Name "x"; Numeral "0"; Name "b"; Numeral "0"; Name "x";
                                              Numeral "0"; Name "b"; Numeral "0"; Name "o";
                                              Numeral "0"; Name "xg"; Numeral "0"; Name "ba"]);
      check "a literal ends where its digits end"
        (kinds "0xFFg 0b10+1 0o7 8" = [Numeral "255"; Name "g"; Numeral "2"; Symbol "+"; Numeral "1"; Numeral "7"; Numeral "8"]);
      check "a longer symbol wins"
        (kinds ~symbols:["0xFFx"] "0xFFx 0xFF" = [Symbol "0xFFx"; Numeral "255"]);
      check "a longer symbol wins before validating its numeral prefix"
        (kinds ~symbols:["0b102x"; "0o178x"] "0b102x 0o178x" = [Symbol "0b102x"; Symbol "0o178x"]);
      let rejected text = match Lexer.scan (Source.whole (source text)) with
        | _ -> None
        | exception Lexer.Error diagnostic -> Some ((Diagnostic.code_name diagnostic.code), Source.slice diagnostic.primary) in
      check "a binary literal has only binary digits" (rejected "0b102" = Some ("lex.numeral", "0b102"));
      check "an octal literal has only octal digits" (rejected "0o178" = Some ("lex.numeral", "0o178"));
      let limit = Lexer.radix_numeral_digits in
      let literal prefix digit length = "0" ^ prefix ^ String.make length digit in
      check "a literal of the most digits is read"
        (List.for_all (fun (prefix, digit) -> rejected (literal prefix digit limit) = None) ["x", 'F'; "b", '1'; "o", '7']);
      check "a longer literal is refused where it is read, whatever its base"
        (List.for_all (fun (prefix, digit) ->
             let text = literal prefix digit (limit + 1) in rejected text = Some ("lex.numeral", text)) ["x", 'F'; "b", '1'; "o", '7']);
      check "leading zeros are not significant digits"
        (rejected ("0x" ^ String.make (10 * limit) '0' ^ String.make limit 'F') = None);
      check "a long decimal numeral is not a conversion" (rejected (String.make (10 * limit) '9') = None));

  run "subscript digits continue a name but never begin one" (fun () ->
      let kinds text = Lexer.scan (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "subscripts, primes and digits continue a name"
        (kinds "N₁ x₀' a₁₂b y1₉ M₉" = [Name "N₁"; Name "x₀'"; Name "a₁₂b"; Name "y1₉"; Name "M₉"]);
      check "a subscript digit does not begin a name"
        (kinds "₁x" = [Symbol "₁"; Name "x"]);
      check "a subscript does not join a numeral" (kinds "2₁" = [Numeral "2"; Symbol "₁"]);
      check "other subscripts are not name characters" (kinds "xₙ" = [Name "x"; Symbol "ₙ"]);
      check "qualified names carry subscripts"
        (kinds "A₁.b₂" = [Name "A₁.b₂"]);
      check "identifiers accept subscripts after the first character"
        (Ident.valid "N₁" && Ident.valid "x₀'" && not (Ident.valid "₁") && not (Ident.valid "xₙ")));

  run "combining marks continue names and type variables" (fun () ->
      let kinds ?(symbols = []) text =
        Lexer.scan ~symbols:(Lexer.symbols symbols) (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "a marked letter is one name"
        (kinds "x\u{0304} R\u{0302} y\u{0303} p\u{0302}₁ a\u{0327}b"
         = [Name "x\u{0304}"; Name "R\u{0302}"; Name "y\u{0303}"; Name "p\u{0302}₁"; Name "a\u{0327}b"]);
      check "a marked Greek letter is one type variable"
        (kinds "θ\u{0302} α\u{0303}'" = [Type_variable "θ\u{0302}"; Type_variable "α\u{0303}'"]);
      check "a mark after a symbol or numeral stands alone unless a symbol includes it"
        (kinds "(n)\u{0304} 0\u{0304}" = [Symbol "("; Name "n"; Symbol ")"; Symbol "\u{0304}"; Numeral "0"; Symbol "\u{0304}"]
         && kinds ~symbols:["+"; "+\u{0302}"] "a +\u{0302} b + c"
            = [Name "a"; Symbol "+\u{0302}"; Name "b"; Symbol "+"; Name "c"]);
      check "a name and a bare letter stay apart" (kinds "R\u{0302} R" = [Name "R\u{0302}"; Name "R"]);
      check "a declared symbol beginning at the mark claims it"
        (kinds ~symbols:["\u{0304}"] "n\u{0304} x\u{0304}" = [Name "n"; Symbol "\u{0304}"; Name "x"; Symbol "\u{0304}"]);
      check "identifiers accept marks after the first character"
        (Ident.valid "x\u{0304}" && Ident.valid "R\u{0302}" && not (Ident.valid "\u{0302}") && not (Ident.word "\u{0304}")
         && Ident.word "x\u{0304}"));

  run "string escapes are a fixed set and decode to valid UTF-8" (fun () ->
      let decode text = match Lexer.scan (Source.whole (source text)) with
        | [|{kind = String value; _}|] -> Some value | _ -> None in
      check "backslash, quote, line feed and tab" (decode {|"\\ \" \n \t"|} = Some "\\ \" \n \t");
      check "Unicode scalar values" (decode {|"\u{3B1}\u{1F600}"|} = Some "α\u{1F600}");
      let rejected_at text escape = match Lexer.scan (Source.whole (source text)) with
        | _ -> false
        | exception Lexer.Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "lex.escape" && Source.slice diagnostic.primary = escape in
      check "byte escapes are not escapes" (rejected_at {|"a\xff"|} {|\x|});
      check "decimal escapes are not escapes" (rejected_at {|"\255"|} {|\2|});
      check "a surrogate is not a scalar value" (rejected_at {|"\u{D800}"|} {|\u{D800}|});
      check "beyond the Unicode range" (rejected_at {|"\u{110000}"|} {|\u{110000}|});
      check "too many digits" (rejected_at {|"\u{0000041}"|} {|\u{0000041|});
      check "an unclosed scalar value" (rejected_at {|"\u{41"|} {|\u{41|});
      check "the decoded text is valid UTF-8"
        (match decode {|"\u{7F}\u{80}\u{7FF}\u{800}\u{FFFF}\u{10000}\u{10FFFF}"|} with
         | Some value -> String.is_valid_utf_8 value && String.length value = 1 + 2 + 2 + 3 + 3 + 4 + 4
         | None -> false));

  run "a character literal holds exactly one character or escape" (fun () ->
      let decode text = match Lexer.scan (Source.whole (source text)) with
        | [|{kind = Character value; _}|] -> Some (Uchar.to_int value) | _ -> None in
      check "a character as itself" (decode "'λ'" = Some 0x3BB);
      check "the escapes of a string"
        (List.map decode [{|'\\'|}; {|'\''|}; {|'"'|}; {|'\"'|}; {|'\n'|}; {|'\t'|}; {|'\u{1F600}'|}]
         = List.map Option.some [0x5C; 0x27; 0x22; 0x22; 0x0A; 0x09; 0x1F600]);
      check "an apostrophe after a name continues it"
        (Array.to_list (Lexer.scan (Source.whole (source "x' y''"))) |> List.map (fun token -> token.Lexer.kind)
         = [Name "x'"; Name "y''"]);
      let rejected code text = match Lexer.scan (Source.whole (source text)) with
        | _ -> false
        | exception Lexer.Error diagnostic -> (Diagnostic.code_name diagnostic.code) = code in
      check "an empty literal" (rejected "lex.character" "''");
      check "two characters" (rejected "lex.character" "'ab'");
      check "an unclosed literal" (rejected "lex.character" "'a b");
      check "a literal at the end" (rejected "lex.unterminated" "'");
      check "an unknown escape" (rejected "lex.escape" {|'\q'|});
      check "a surrogate" (rejected "lex.escape" {|'\u{D800}'|}));

  run "a name between backticks is read whole, and any other backtick is refused where it is" (fun () ->
      let kinds text = Lexer.scan (Source.whole (source text)) |> Array.to_list |> List.map (fun token -> token.Lexer.kind) in
      check "an operator is two backticks around the name's own tokens"
        (kinds "a `coprime` b" = [Name "a"; Symbol "`"; Name "coprime"; Symbol "`"; Name "b"]);
      check "a qualified name is read as it is anywhere"
        (kinds "a `Divisibility.coprime` b" = [Name "a"; Symbol "`"; Name "Divisibility.coprime"; Symbol "`"; Name "b"]);
      check "a lowercase path keeps its dots"
        (kinds "a `r.less` b" = [Name "a"; Symbol "`"; Name "r"; Symbol "."; Name "less"; Symbol "`"; Name "b"]);
      check "a declared backticked symbol is read as one token"
        (Lexer.scan ~symbols:(Lexer.symbols ["`coprime`"]) (Source.whole (source "a `coprime` b `coprimes` c"))
         |> Array.to_list |> List.map (fun token -> token.Lexer.kind)
         = [Name "a"; Symbol "`coprime`"; Name "b"; Symbol "`"; Name "coprimes"; Symbol "`"; Name "c"]);
      let rejected text = match Lexer.scan (Source.whole (source text)) with
        | _ -> None
        | exception Lexer.Error diagnostic -> Some (Diagnostic.code_name diagnostic.code, Source.slice diagnostic.primary) in
      check "a space inside the backticks" (rejected "a ` coprime` b" = Some ("lex.backtick", "` coprime`"));
      check "two names" (rejected "a `co prime` b" = Some ("lex.backtick", "`co prime`"));
      check "a symbol" (rejected "a `+` b" = Some ("lex.backtick", "`+`"));
      check "nothing" (rejected "a `` b" = Some ("lex.backtick", "``"));
      check "a trailing dot" (rejected "a `r.` b" = Some ("lex.backtick", "`r.`"));
      check "a backtick never closed" (rejected "a `coprime b" = Some ("lex.unterminated", "`"));
      check "nor closed on its own line" (rejected "a `coprime\nb` c" = Some ("lex.unterminated", "`"));
      check "documentation, comments and literals keep their backticks"
        (kinds "\"`x\" /* ` */ // `\n'`'" = [String "`x"; Character (Uchar.of_char '`')]);
      let documented = Lexer.scan_theory (Source.whole (source "/// Writes `a `coprime` b` and ``x ` y``.\nlemma l: shows a `coprime` b")) in
      check "a documentation line keeps its code spans whole"
        (match documented.(0).kind with
         | Documentation range -> Source.slice range = " Writes `a `coprime` b` and ``x ` y``."
         | _ -> false);
      check "the statement after it reads its operator"
        (Array.exists (fun token -> token.Lexer.kind = Symbol "`") documented);
      check "the name an operator encloses" (Lexer.backticked "`Divisibility.coprime`" = Some "Divisibility.coprime");
      check "is the name alone" (List.for_all (fun text -> Lexer.backticked text = None)
                                   ["coprime"; "`coprime"; "`a` `b`"; "`a b`"; "`coprime` "; "``"]);
      check "text that is not UTF-8 is no operator" (List.for_all (fun text -> Lexer.backticked text = None)
                                                       ["`a\xFF`"; "`\xC3`"; "\xFF"; "`a.\x80b`"]));

  run "quoting writes literals that read back as the text, escaping what would not show" (fun () ->
      List.iter (fun code ->
          let character = Uchar.of_int code in
          let quoted = Lexer.quote_character character in
          check (Printf.sprintf "U+%04X is escaped" code) (String.length quoted > 3 && quoted.[1] = '\\');
          check (Printf.sprintf "U+%04X reads back" code)
            (match Lexer.scan (Source.whole (source quoted)) with
             | [|{kind = Character value; _}|] -> Uchar.equal value character | _ -> false))
        [0x0; 0x1F; 0x7F; 0x85; 0xA0; 0xAD; 0x200B; 0x200E; 0x202E; 0x2066; 0xFEFF; 0xE000; 0xFFFE; 0x10FFFF];
      List.iter (fun text ->
          check ("the string " ^ String.escaped text ^ " reads back")
            (match Lexer.scan (Source.whole (source (Lexer.quote text))) with
             | [|{kind = String value; _}|] -> value = text | _ -> false))
        [""; "ab"; "\"\\\n\t"; "λ→∀"; "\u{202E}x"]);

  run "embedded OCaml uses its own comment and literal grammar" (fun () ->
      let document = source {test|ML Local : { val brace : char } = {
let text = {tag| } (* text *) |tag}
let extension = {%example tag| } " (* text *) |tag}
let escaped = "\" }"
let brace = '}'
let apostrophe = '\''
let character = '\125'
let identity (x : 'a) = x
let record = { contents = { contents = '}' } }
(* A quote character '"' and (* nested } *) comments. *)
} lemma following: shows T by truth|test} in
      let blocks = Lexer.scan ~embedded_ml:true (Source.whole document) |> Array.to_list
          |> List.filter_map (fun token -> match token.Lexer.kind with ML_block range -> Some range | _ -> None) in
      check "two explicit module fragments" (List.length blocks = 2);
      check "signature body" (Source.slice (List.hd blocks) = " val brace : char ");
      check "implementation not cut at quoted braces"
        (String.ends_with ~suffix:"(* A quote character '\"' and (* nested } *) comments. *)\n"
          (Source.slice (List.nth blocks 1))));

  run "long OCaml quoted-string delimiters do not allocate per body byte" (fun () ->
      let delimiter = String.make 3000 'a' in
      let text = "{" ^ delimiter ^ "|" ^ String.make 40000 'x' ^ "@{thm hidden}" ^ "|" ^ delimiter ^ "}" in
      let input = Source.whole (source text) in
      let before = Gc.allocated_bytes () in
      let fragments = Ocaml_fragment.fragments input in
      let allocated = Gc.allocated_bytes () -. before in
      check "quoted content remains plain text"
        (match fragments with Ok [Ocaml_fragment.Text range] -> Source.slice range = text | _ -> false);
      check "scanning does not copy the delimiter for every byte" (allocated < 15000000.));

  run "malformed fragments and resource limits are located" (fun () ->
      let rejected code read = match read () with
        | _ -> false
        | exception Lexer.Error diagnostic -> (Diagnostic.code_name diagnostic.code) = code && Source.version diagnostic.primary.source = 7 in
      check "unterminated comment" (rejected "lex.unterminated" (fun () -> Lexer.scan (Source.whole (source "/*"))));
      check "unterminated OCaml block" (rejected "lex.ocaml" (fun () ->
          Lexer.scan ~embedded_ml:true (Source.whole (source "ML Local : { val x : int"))));
      check "nesting budget" (rejected "lex.nesting" (fun () -> Lexer.scan ~max_nesting:1 (Source.whole (source "/* /* */ */"))));
      check "token budget" (rejected "lex.tokens" (fun () -> Lexer.scan ~max_tokens:1 (Source.whole (source "x y"))));
      (* A theory is bounded command by command, not as a whole. *)
      let command = "def c = True\n" in
      let commands = Lexer.command_tokens / 4 + 1 in
      let theory = Source.make ~uri:"file:///Wide.grd" ~version:7 (String.concat "" (List.init commands (fun _ -> command))) in
      check "a theory may have more tokens than one command"
        (Array.length (Lexer.scan_theory (Source.whole theory)) = 4 * commands);
      let pathological = source ("def c = " ^ String.concat " ∧ " (List.init (Lexer.command_tokens / 2 + 1) (fun _ -> "True"))) in
      check "one command of more tokens than the bound is refused, naming the bound"
        (match Lexer.scan (Source.whole pathological) with
         | _ -> false
         | exception Lexer.Error diagnostic ->
             (Diagnostic.code_name diagnostic.code) = "lex.tokens"
             && diagnostic.message = "the text read has more than 100000 tokens, the most one command or term may have");
      let failure text = match Lexer.scan (Source.whole (source text)) with
        | _ -> None
        | exception Lexer.Error diagnostic -> Some diagnostic in
      check "an unclosed comment is reported at its opening" (match failure "x /* a /* b */ c" with
          | Some diagnostic -> (Diagnostic.code_name diagnostic.code) = "lex.unterminated" && diagnostic.primary.start = 2
                               && diagnostic.message = "“/*” is never closed by “*/”"
          | None -> false);
      check "the innermost unclosed comment is the one reported" (match failure "/* a /* b" with
          | Some diagnostic -> diagnostic.primary.start = 5
          | None -> false);
      List.iter (fun (text, literal) ->
          check ("an unclosed " ^ literal ^ " literal is reported at its opening quote, with where the input ends: " ^ text)
            (match failure text with
             | Some diagnostic ->
                 (Diagnostic.code_name diagnostic.code) = "lex.unterminated" && diagnostic.primary.start = 2
                 && diagnostic.primary.stop = 3 && diagnostic.message = "unterminated " ^ literal ^ " literal"
                 && (match diagnostic.related with
                     | [{range; message = "the input ends here"}] -> range.start = String.length text && range.stop = range.start
                     | _ -> false)
             | None -> false))
        ["x \"a long\nstring", "string"; "x \"ends in an escape \\", "string"; "x '", "character"];
      List.iter (fun (character, description, replacement) ->
          check ("an invisible character is rejected: " ^ description) (match failure ("x" ^ character ^ "y") with
              | Some diagnostic ->
                  (Diagnostic.code_name diagnostic.code) = "lex.invisible" && Source.slice diagnostic.primary = character
                  && diagnostic.message = description ^ " is not allowed in source text"
                  && (match diagnostic.suggestions with
                      | [{edits = [{replacement = edit; _}]; _}] -> edit = replacement
                      | _ -> false)
              | None -> false))
        [ "\u{FEFF}", "a byte order mark (U+FEFF)", "";
          "\u{00A0}", "a no-break space (U+00A0)", " ";
          "\u{202F}", "a narrow no-break space (U+202F)", " ";
          "\u{200B}", "a zero-width space (U+200B)", "";
          "\u{200D}", "a zero-width joiner (U+200D)", "";
          "\u{2003}", "a typographic space (U+2003)", " ";
          "\u{3000}", "an ideographic space (U+3000)", " ";
          "\u{2028}", "a line separator (U+2028)", "";
          "\u{E000}", "a private-use character (U+E000)", "";
          "\b", "a control character (U+0008)", "";
          "\012", "a control character (U+000C)", " ";
          "\127", "a control character (U+007F)", "" ];
      check "an invisible character in a comment is the comment's own" (failure "/* \u{00A0} */ x" = None);
      (* One spelling for each name: a precomposed letter is refused with
         the decomposed spelling that reads as the name or type variable. *)
      List.iter (fun (text, letter, message, decomposed, kind) ->
          check ("a precomposed letter is refused: " ^ text) (match failure text with
              | Some diagnostic ->
                  Diagnostic.code_name diagnostic.code = "lex.precomposed" && Source.slice diagnostic.primary = letter
                  && diagnostic.message = message
                  && (match diagnostic.suggestions with
                      | [{edits = [{replacement; _}]; _}] -> replacement = decomposed
                      | _ -> false)
              | None -> false);
          check ("its decomposition reads as one token: " ^ text)
            (match Lexer.scan (Source.whole (source decomposed)) with
             | [| token |] -> token.kind = kind
             | _ -> false))
        [ "x\u{0101}", "\u{0101}", "\u{0101} is a precomposed letter; a name writes it as the letter a followed by the combining mark U+0304",
          "a\u{0304}", Lexer.Name "a\u{0304}";
          "M\u{00F6}bius", "\u{00F6}", "\u{00F6} is a precomposed letter; a name writes it as the letter o followed by the combining mark U+0308",
          "o\u{0308}", Lexer.Name "o\u{0308}";
          "\u{01D6}", "\u{01D6}", "\u{01D6} is a precomposed letter; a name writes it as the letter u followed by the combining marks U+0308 and U+0304",
          "u\u{0308}\u{0304}", Lexer.Name "u\u{0308}\u{0304}";
          "\u{03AC}", "\u{03AC}", "\u{03AC} is a precomposed letter; a name writes it as the letter \u{03B1} followed by the combining mark U+0301",
          "\u{03B1}\u{0301}", Lexer.Type_variable "\u{03B1}\u{0301}" ];
      check "a precomposed letter in a comment or string is the text's own"
        (failure "/* M\u{00F6}bius */ \"M\u{00F6}bius\"" = None);
      (* A character that reorders what is shown is refused even where text
         is the writer's own, as reordering hides what the code says. *)
      List.iter (fun text ->
          check ("a direction-changing character is refused: " ^ String.escaped text)
            (match failure text with
             | Some diagnostic ->
                 Diagnostic.code_name diagnostic.code = "lex.invisible"
                 && Source.slice diagnostic.primary = "\u{202E}"
                 && diagnostic.message = "a right-to-left override (U+202E) is not allowed anywhere in source text, \
                                          since it changes the order in which the text around it is shown; \
                                          a literal writes it \\u{202E}"
             | None -> false))
        ["x \u{202E}y"; "// a \u{202E}comment\nx"; "/* \u{202E} */ x"; "\"a \u{202E}string\""; "'\u{202E}'"];
      check "a direction-changing character in documentation is refused"
        (match Lexer.scan ~documentation:true (Source.whole (source "/// \u{2067}reordered\nx")) with
         | _ -> false
         | exception Lexer.Error diagnostic -> Source.slice diagnostic.primary = "\u{2067}");
      check "a literal escapes a direction-changing character" (failure "\"\\u{202E}\"" = None));
  run "antiquotations respect OCaml literals and mathematical comments" (fun () ->
      let document = source {test|ML Local : { val t : Kernel.term } = {
let ignored = "@{term missing}"
let quoted = {tag|@{thm absent}|tag}
(* @{term also_absent} *)
let t = @{term /* } /* nested */ */ T}
let ty = @{type prop // ignored closing brace }
}
let doc = @{term /// ignored closing brace } and ML Bogus : {
 T}
let brace = @{term c = '}' ∧ d = '\u{7D}' ∧ x' = x''}
} lemma following: shows T by truth|test} in
      let blocks = Lexer.scan ~embedded_ml:true (Source.whole document) |> Array.to_list
          |> List.filter_map (fun token -> match token.Lexer.kind with ML_block range -> Some range | _ -> None) in
      let implementation = List.nth blocks 1 in
      let fragments = match Ocaml_fragment.fragments implementation with
        | Ok fragments -> fragments | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let quotations = List.filter_map (function Ocaml_fragment.Quotation quote -> Some quote | _ -> None) fragments in
      check "only real quotations extracted" (List.length quotations = 4);
      check "a brace in a character literal closes nothing"
        (Source.slice (List.nth quotations 3).Ocaml_fragment.body = "c = '}' ∧ d = '\\u{7D}' ∧ x' = x''");
      check "original source retained" (List.for_all (fun quote -> quote.Ocaml_fragment.range.source == document) quotations);
      check "term and type kinds retained" (List.map (fun quote -> quote.Ocaml_fragment.kind) quotations = [Term; Type; Term; Term]));
  run "a bracket left open stops at the next heading or ML command" (fun () ->
      let kinds text = Lexer.scan_theory (Source.whole (source text)) |> Array.to_list
          |> List.filter_map (fun token -> match token.Lexer.kind with
              | Heading_title title -> Some ("heading " ^ title)
              | ML_block range -> Some ("ML " ^ String.trim (Source.slice range))
              | _ -> None) in
      check_eq "the heading and both fragments after an unclosed parenthesis" ~show:(String.concat "; ")
        ["heading Later"; "ML val x : int"; "ML let x = 'a'"; "heading Last"]
        (kinds "def f = (g x

section Later

ML Name : { val x : int } = { let x = 'a' }
  subsection Last
");
      check "a heading word that continues a line is no heading"
        (kinds "def f = (g x section Later" = []);
      check "a heading word after a dot continues the command"
        (kinds "def f = (g x.
section Later" = []));
  run "only the braces of an ML command are OCaml" (fun () ->
      let blocks text = Lexer.scan ~embedded_ml:true ~documentation:true (Source.whole (source text)) |> Array.to_list
          |> List.filter (fun token -> match token.Lexer.kind with ML_block _ -> true | _ -> false) in
      check "a method named ML leaves later braces mathematical"
        (blocks "method ML = Mod.value lemma x: shows {y | (* T} by truth" = []);
      check "an ML command that stops early leaves later braces mathematical"
        (blocks "ML Broken lemma x: shows {y | T} = {z | T} by truth" = []);
      check "a brace inside brackets is not a block"
        (blocks "ML Name : ({ x }) = { y }" = []);
      check_eq "both blocks of a well-formed command, across documentation" ~show:string_of_int 2
        (List.length (blocks "ML Name :\n/// interface\n{ val x : int } = { let x = 1 }")));
  finish ()
