(** Native clients for the library's optional-value sequencing operations. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "MaybeClient" {|theory MaybeClient where
open import Data.Maybe.Basic
open import Data.Sum.Basic

/// Sequence an optional computation.
def sequence : maybe α → (α → maybe β) → maybe β where sequence value operation = Data.Maybe.Basic.bind value operation

/// Flatten optional values.
def flatten : maybe (maybe α) → maybe α where flatten value = join value

/// Select a fallback for an absent value.
def fallback : α → maybe α → α where fallback value option = default value option

/// Continue only from the right side of a sum.
def sequence_sum : (α + β) → (β → α + γ) → α + γ where
  sequence_sum value operation = Data.Sum.Basic.bind value operation
|}

let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = ["MaybeClient.sequence"; "MaybeClient.flatten"; "MaybeClient.fallback"; "MaybeClient.sequence_sum"] in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///maybe.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["MaybeClient"]
roots = ["MaybeClient.sequence", "MaybeClient.flatten", "MaybeClient.fallback", "MaybeClient.sequence_sum"]
[targets.test]
profile = %S
|} profile))) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "library optional sequencing runs natively" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (sequence (Just 3) (fun n -> Just (n + 1)) = Just 4);
  assert (sequence Nothing (fun _ -> failwith "called") = Nothing);
  assert (flatten (Just (Just 3)) = Just 3);
  assert (flatten (Just Nothing) = Nothing);
  assert (fallback 9 Nothing = 9);
  assert (fallback 9 (Just 4) = 4);
  assert (sequence_sum (Inl "stop") (fun _ -> failwith "called") = Inl "stop");
  assert (sequence_sum (Inr 3) (fun n -> Inr (n + 1)) = Inr 4)|} (generate "ocaml");
      Native_client.rust ~external_client:true ~client:{|fn main() {
    assert!(matches!(sequence(Maybe::Just(3), |n| Maybe::Just(n + 1)), Maybe::Just(4)));
    assert!(matches!(sequence(Maybe::<i32>::Nothing, |_| -> Maybe<i32> { panic!("called") }), Maybe::Nothing));
    assert!(matches!(flatten(Maybe::Just(Maybe::Just(3))), Maybe::Just(3)));
    assert!(matches!(flatten(Maybe::<Maybe<i32>>::Just(Maybe::Nothing)), Maybe::Nothing));
    assert_eq!(fallback(9, Maybe::Nothing), 9);
    assert_eq!(fallback(9, Maybe::Just(4)), 4);
    let stopped = sequence_sum(Sum::<String, i32>::Inl(String::from("stop")), |_| -> Sum<String, i32> { panic!("called") });
    assert!(matches!(stopped, Sum::Inl(message) if message == "stop"));
    let continued = sequence_sum(Sum::<String, i32>::Inr(3), |n| Sum::Inr(n + 1));
    assert!(matches!(continued, Sum::Inr(4)));
}|} (generate "rust"));
  finish ()
