(** Parsing source mapping requests grants no representation authority. *)
open Graded
open Check
let theory = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Language.Extraction.Mappings.Word"
let declaration = {|native_mapping field : word 4 where
 unsigned_bitvector 4
 encode (unsigned : word 4 → ℕ)
 decode (from_natural : ℕ → word 4)
 model Language.Extraction.BitVector.natural_arithmetic_model
 certificate Language.Extraction.Mappings.Word.word_natural_representation
 target "custom-backend" unsigned 32|}
let parse text = Parser.parse_command_range (Theory.syntax theory) ~scope:(Theory.scope theory)
    ~registered:(Theory.registered_fact theory)
    (Source.whole (Source.make ~uri:"memory:///request.grd" ~version:0 text))
let () =
  run "typed source request preserves terms and origins" (fun () ->
      let command = match parse declaration with Ok command -> command | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let spec = match command with Command.Native_mapping (Unsigned spec) -> spec | _ -> failwith "wrong parsed command" in
      check "logical width and configurable target retained"
        (spec.width = Native_mapping_spec.Bits 4 && (List.hd spec.requests).backend = "custom-backend"
         && (List.hd spec.requests).containers = [32]);
      check "map terms have no unresolved dictionary variables" (Kernel.free_variables spec.encode=[] && Kernel.free_variables spec.decode=[]);
      check "model and certificate origins remain distinct"
        (spec.model_source.start < spec.certificate_source.start);
      refused_reporting "raw command application cannot publish a package" "checked source" (fun () -> Theory.apply theory command));
  run "malformed request has source diagnostic" (fun () ->
      let text = "native_mapping field : word 4 where unsigned_bitvector 0" in
      check "zero width refused during parsing" (match parse text with Error diagnostic ->
          String.length (Diagnostic.to_string diagnostic)>0 | Ok _ -> false));
  finish ()
