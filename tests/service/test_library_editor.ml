(** Check library documents in a fresh editor session, then edit a source
    dependency beneath a closed intermediary. *)
open Graded
open Graded_editor
open Graded_wire.Json
open Check

let workspace = Workspace.create "../src/mathematics"
let read = Workspace.read workspace
let base = Foundation.create (Bootstrap.create ())
let source name = match read (Theory_name.of_string name) with Ok source -> source | Error message -> failwith message
let codec = source "Data.Codec.NaturalBit"
let certificates = source "Logic.Propositional.CNF.Certificates"

let initial () =
  let authority = Theory_loader.authority ?verifier:(Library_fixture.verifier ())
      ~source_exists:(Workspace.readable workspace) base in
  let session = Lsp_session.create ~authority ~read ~name_of_uri:(Workspace.name_of_uri workspace) base in
  fst (Lsp_session.receive session (Object ["jsonrpc", String "2.0"; "id", integer 0;
      "method", String "initialize"; "params", Object ["capabilities", Object []]]))

let open_document session source =
  fst (Lsp_session.receive session (Lsp_json.notification "textDocument/didOpen" (Object [
      "textDocument", Object ["uri", String (Source.uri source); "version", integer 1;
        "languageId", String "graded"; "text", String (Source.text source)]])))

let drain session =
  let rec next remaining session =
    let session, job, _ = Lsp_session.next session in
    match job with
    | None -> session
    | Some job ->
        if remaining = 0 then failwith "editor import checks did not settle";
        let outcome = Lsp_session.run ~jobs:4 job ~read in
        next (remaining - 1) (fst (Lsp_session.finish session outcome)) in
  next 8 session

let document session source =
  List.find (fun (document : Document_engine.document) ->
      Source.uri document.source = Source.uri source) (Lsp_session.documents session)

let checked ?version session source =
  let document = document session source in
  match document.status with
  | Checked _ -> Option.iter (fun expected ->
      check "the checked buffer has the requested version" (Source.version document.buffer = expected)) version
  | Failed {diagnostic; _} -> failwith (Diagnostic.to_string diagnostic)
  | Pending | Checking -> failwith "editor document did not finish checking"

let () =
  run "a cold certificate document loads and survives codec edits through closed intermediaries" (fun () ->
      let session = drain (open_document (initial ()) certificates) in
      checked session certificates;
      let session = drain (open_document session codec) in
      checked ~version:1 session codec;
      let session, _ = Lsp_session.receive session (Lsp_json.notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String (Source.uri codec); "version", integer 2];
          "contentChanges", Array [Object ["text", String (Source.text codec ^ "\n")]]])) in
      check "the edit invalidates the certificate document through its closed imports"
        (match (document session certificates).status with Pending -> true | _ -> false);
      let session = drain session in
      checked ~version:2 session codec;
      checked session certificates);
  finish ()
