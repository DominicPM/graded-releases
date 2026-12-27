[@@@warning "+4"]

open Graded
open Graded_wire.Json

type proof = Unavailable | Selected of Query_result.proof_state

type t = {
  source : Source.t;
  generation : int;
  state : Checking_state.document;
  diagnostic : Diagnostic.t option;
  message : string option;
  proof : proof;
}

let encode reply =
  let message = match reply.message, reply.proof with
    | Some message, _ -> Some message
    | None, Selected Unobserved -> Some "No proof at this position."
    | None, (Unavailable | Selected (Observed _)) -> None in
  let proof = match reply.proof with
    | Unavailable | Selected Unobserved -> ["observations", Array []; "goals", Array []]
    | Selected (Observed _ as observed) -> Query_result.proof_state_fields observed in
  Object (["uri", String (Source.uri reply.source); "version", integer (Source.version reply.source);
           "generation", integer reply.generation; "state", String (Checking_state.to_string reply.state)]
          @ Option.fold ~none:[] ~some:(fun diagnostic -> ["diagnostic", Lsp_json.diagnostic ~related:true diagnostic])
            reply.diagnostic
          @ Option.fold ~none:[] ~some:(fun message -> ["message", String message]) message
          @ proof)
