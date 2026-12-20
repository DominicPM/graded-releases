(* The binding table's notation templates: an atomic template is accepted
   and printed with its arguments in its slots, any other is refused when
   the table is loaded, and a template is never written without its
   arguments or with the wrong number of them. *)

let fails f = match f () with _ -> false | exception Failure _ -> true

let table rows =
  let path = Filename.temp_file "library" ".tsv" in
  Out_channel.with_open_bin path (fun out -> output_string out (String.concat "\n" rows ^ "\n"));
  path

let refused template = fails (fun () -> Library.load (table ["refused\t" ^ template ^ "\tOwner"]))

let () =
  Library.load (table ["absolute\t|·|\tExample.Absolute"; "floor\t⌊·⌋\t"; "pair\t⟨·, ·⟩\t";
                       "negate\tnegate\t"]);
  assert (Library.template "absolute" = Some ["|"; "|"]);
  assert (Library.template "pair" = Some ["⟨"; ", "; "⟩"]);
  assert (Library.template "negate" = None);
  assert (Library.text "absolute" = "|·|");
  assert (Library.owners "absolute" = ["Example.Absolute"]);
  assert (fails (fun () -> Library.name "absolute"));
  assert (not (List.mem "|·|" (Library.names ())));
  let x = Graded.Name "x" and y = Graded.Name "y" in
  let absolute term = Graded.Apply (Graded.Library "absolute", [term]) in
  let negate term = Graded.Apply (Graded.Library "negate", [term]) in
  assert (Graded.flat (absolute x) = "|x|");
  assert (Graded.flat (absolute (Graded.Infix (Graded.minus, absolute x, y))) = "||x| - y|");
  assert (Graded.flat (negate (absolute x)) = "negate |x|");
  assert (Graded.flat ~level:Graded.atomic (absolute (negate x)) = "|negate x|");
  assert (Graded.flat (Graded.Apply (Graded.Library "pair", [x; negate y])) = "⟨x, negate y⟩");
  assert (Graded.flat (Graded.Apply (Graded.Library "floor", [Graded.If (Graded.Name "c", x, y)]))
          = "⌊if c then x else y⌋");
  assert (fails (fun () -> Graded.flat (Graded.Library "absolute")));
  assert (fails (fun () -> Graded.flat (Graded.Apply (Graded.Library "pair", [x]))));
  assert (Graded.layout ~width:12 ~column:0 (Graded.Apply (Graded.Library "pair", [negate x; negate y]))
          = ["⟨negate x,"; " negate y⟩"]);
  List.iter (fun template -> assert (refused template))
    ["·!"; "-·"; "f ·"; "f(·)"; "(· + ·"; "(·) + (·)"; "⟨··⟩"; "|· |"; "[·]x"]


let () =
  let owner = "Example.Word.Bitvector.Basic" and extraction = "Example.Word.Bitvector.Extraction" in
  let aliases = [owner, "Bitvector"; extraction, "BitvectorExtraction"] in
  let body = {|/// Leave Example.Word.Bitvector.Basic.value in documentation.
/* Leave Example.Word.Bitvector.Basic.value and /* nested */ comments alone. */
let a = "Example.Word.Bitvector.Basic.value \" Example.Word.Bitvector.Basic.size" in
(Example.Word.Bitvector.Basic.value x, Example.Word.Bitvector.Basic.size x,
 ¬Example.Word.Bitvector.Basic.value y, Example.Word.Bitvector.Extraction.concatenate x y)|} in
  let expected = {|/// Leave Example.Word.Bitvector.Basic.value in documentation.
/* Leave Example.Word.Bitvector.Basic.value and /* nested */ comments alone. */
let a = "Example.Word.Bitvector.Basic.value \" Example.Word.Bitvector.Basic.size" in
(Bitvector.value x, Bitvector.size x,
 ¬Bitvector.value y, Example.Word.Bitvector.Extraction.concatenate x y)|} in
  let imports = ["qualified " ^ extraction; owner; "qualified " ^ owner] in
  let headers, code = Library.render_body ~aliases imports body in
  assert (headers = "open import Example.Word.Bitvector.Basic as Bitvector\nimport Example.Word.Bitvector.Extraction");
  assert (code = expected);
  let unqualified, original = Library.render_body ~aliases:[] imports body in
  assert (unqualified = Library.render_imports imports && original = body);
  let collision = "let Bitvector = x in\n" ^ body in
  let no_alias, kept = Library.render_body ~aliases imports collision in
  assert (no_alias = Library.render_imports imports && kept = collision);
  let headers, _ = Library.render_body ~aliases ["qualified " ^ owner] body in
  assert (headers = "import Example.Word.Bitvector.Basic as Bitvector")

let () =
  Library.load (table ["pure\tpure\t"]);
  let open Graded in
  let read name =
    Bind (Variable "result",
      Apply (Name name, [Name "address"; Name "access_descriptor"]),
      Apply (Library "pure", [Name "result"])) in
  let dispatch =
    Case (Name "width",
      [Literal_pattern "8", read "read8";
       Literal_pattern "16", read "read16";
       Wildcard, read "read32"]) in
  let rendered = layout ~width:68 ~column:4 ~level:1 dispatch in
  assert (List.exists (String.starts_with ~prefix:"       8 ⇒ (let result ←") rendered);
  assert (List.exists (String.starts_with ~prefix:"       16 ⇒ (let result ←") rendered);
  assert (List.exists (String.starts_with ~prefix:"       _ ⇒ let result ←") rendered)
