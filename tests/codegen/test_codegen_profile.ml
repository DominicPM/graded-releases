open Graded
open Graded_codegen
open Check

let parse text = Profile.parse (Source.make ~uri:"memory:///profile.toml" ~version:0 text)
let rejected message text = match parse text with
  | Error [problem] -> problem.Problem.message = message
  | _ -> false

let () =
  run "duplicate profile paths are rejected after many distinct entries" (fun () ->
      let declarations = List.init 3000 (fun i -> Printf.sprintf "[targets.native.symbols.s%d]\n" i)
        |> String.concat "" in
      check "the repeated table is identified"
        (rejected "duplicate profile table" (declarations ^ "[targets.native.symbols.s0]\n"));
      let keys = List.init 3000 (fun i -> Printf.sprintf "k%d = 0\n" i) |> String.concat "" in
      check "the repeated key is identified"
        (rejected "duplicate profile key" ("[targets.native.options]\n" ^ keys ^ "k0 = 1\n")));
  run "distinct selector paths preserve original source order" (fun () ->
      let source = {|version = 1
theories = ["Example"]
roots = ["Example.root"]
[targets.native]
profile = "rust-2024-v1"
[targets.native.symbols."Example.root"]
name = "first"
file = "module.rs"
|} in
      match parse source with
      | Error _ -> check "profile is valid" false
      | Ok configuration ->
          let symbol = List.hd (List.hd configuration.targets).symbols in
          let slice = Source.slice symbol.selector_source in
          check "selector retains the original range" (slice = "\"Example.root\"");
          check "all selector attributes remain available" (symbol.name = Some "first" && symbol.file = Some "module.rs"));
  run "target mapping defaults preserve selection provenance and overrides" (fun () ->
      let source = {|version = 1
theories = ["Example"]
roots = ["Example.root"]
mappings = ["Example.common"]
[targets.first]
profile = "rust-2024-v1"
[targets.second]
profile = "ocaml-5.5-v1"
mappings = ["Example.local"]
[targets.third]
profile = "ocaml-5.5-v1"
mappings = []
|} in
      match parse source with
      | Error _ -> check "profile with mapping defaults is valid" false
      | Ok configuration ->
          let target name = List.find (fun (target : Profile.target) -> target.name = name) configuration.targets in
          let first = (target "first").mappings and second = (target "second").mappings in
          check "absent target selection inherits the shared package"
            (List.map (fun (selection : Profile.mapping_selection) -> selection.package) first = ["Example.common"]);
          check "target mapping replaces the default"
            (List.map (fun (selection : Profile.mapping_selection) -> selection.package) second = ["Example.local"]);
          check "an explicit empty selection disables the default" ((target "third").mappings = []);
          check "inherited and overridden selections retain their actual source ranges"
            (Source.slice (List.hd first).source = "\"Example.common\"" &&
             Source.slice (List.hd second).source = "\"Example.local\""));
  finish ()
