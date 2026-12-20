(** Type parameters that no field uses: Rust requires every parameter of a
    struct to occur in a field, so a struct whose parameter only tags its
    values carries a PhantomData marker, which constructions fill and
    patterns ignore. OCaml allows such a parameter as it is. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "PhantomClient" {|theory PhantomClient where
open import Data.Boolean.Basic

/// A flag tagged by the kind of value it describes.
structure tagged α =
  /// The flag itself.
  flag : bool

/// A flag tagged by the kind of value it describes, as a datatype.
data marked α = Marked bool

/// The same flag, tagged by another kind.
def retag : tagged α → tagged β where retag t = mk_tagged (flag t)

/// The flag of a tagged value, as a marked one.
def mark : tagged α → marked α where mark t = Marked (flag t)

/// The flag of a marked value.
fun unmark : marked α → bool where unmark (Marked value) = value
|}

let roots = List.map (( ^ ) "PhantomClient.") ["retag"; "mark"; "unmark"]

let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///phantom.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"PhantomClient\"]\nroots = [%s]\n[targets.test]\nprofile = %S\n"
         (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  let target = List.hd parsed.targets in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "a parameter no field uses is marked in Rust and kept in OCaml" (fun () ->
      Native_client.rust ~client:{|fn main() {
    let tagged: Tagged<u8> = Tagged { flag: Bool::True, phantom: PhantomData };
    let retagged: Tagged<u16> = retag(tagged);
    assert!(matches!(unmark(mark(retagged)), Bool::True));
    let Marked(value, _) = mark::<u32>(Tagged { flag: Bool::False, phantom: PhantomData });
    assert!(matches!(value, Bool::False));
}|} (generate "rust");
      Native_client.ocaml ~client:{|let () =
  let tagged : int tagged = { flag = True } in
  let retagged : string tagged = retag tagged in
  assert (unmark (mark retagged) = True)|} (generate "ocaml"));
  finish ()
