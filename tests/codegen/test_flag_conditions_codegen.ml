(** Compile a sixteen-way condition test over a four-flag record and check its
    complete truth table. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "FlagConditions" ({|theory FlagConditions where
open import Data.Boolean.Basic
open import Data.Boolean.Equality
open import Foundations.DecidableEquality
|} ^ Presentations.imports ^ {|/// Four Boolean condition flags: negative, zero, carry and overflow.
structure nzcv = n_flag : bool, z_flag : bool, c_flag : bool, v_flag : bool
/// Sixteen condition codes in encoding order; both AL and NV always hold.
data condition = EQ | NE | CS | CC | MI | PL | VS | VC | HI | LS | GE | LT | GT | LE | AL | NV
/// Test a condition code against the flags, comparing truth values with `==`.
fun condition_holds : condition → nzcv → bool where
  condition_holds EQ flags = z_flag flags |
  condition_holds NE flags = notb z_flag flags |
  condition_holds CS flags = c_flag flags |
  condition_holds CC flags = notb c_flag flags |
  condition_holds MI flags = n_flag flags |
  condition_holds PL flags = notb n_flag flags |
  condition_holds VS flags = v_flag flags |
  condition_holds VC flags = notb v_flag flags |
  condition_holds HI flags = c_flag flags && notb z_flag flags |
  condition_holds LS flags = notb (c_flag flags && notb z_flag flags) |
  condition_holds GE flags = (n_flag flags == v_flag flags) |
  condition_holds LT flags = notb (n_flag flags == v_flag flags) |
  condition_holds GT flags = (n_flag flags == v_flag flags) && notb z_flag flags |
  condition_holds LE flags = notb ((n_flag flags == v_flag flags) && notb z_flag flags) |
  condition_holds (AL | NV) flags = True
|})
let theory = loaded.theory
let contexts = theory :: List.map snd loaded.dependencies
let root = "FlagConditions.condition_holds"
let target profile = chosen (Profile.parse (Source.make ~uri:"memory:///flag-conditions.toml" ~version:0
    (Printf.sprintf {|version = 1
theories = ["FlagConditions"]
roots = [%S]
[targets.test]
profile = %S
|} root profile))) |> fun configuration -> List.hd configuration.targets
let client profile candidate =
  let directory = Filename.temp_file "graded-flag-conditions-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output text) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
        ~description:"flag condition native truth table" ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    List.iter (fun (artifact : Native.artifact) -> write artifact.path artifact.contents) candidate.Native.artifacts;
    let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
    let executable = Filename.concat directory "client" in
    if String.equal profile Compatibility.rust.id then begin
      write "client.rs" (Printf.sprintf "include!(%S);\n" source.path ^ {|fn main() {
  for bits in 0u8..16 { for code in 0..16 {
      let n = bits & 8 != 0; let z = bits & 4 != 0;
      let c = bits & 2 != 0; let v = bits & 1 != 0;
      let condition = match code {
          0 => Condition::Eq, 1 => Condition::Ne, 2 => Condition::Cs, 3 => Condition::Cc,
          4 => Condition::Mi, 5 => Condition::Pl, 6 => Condition::Vs, 7 => Condition::Vc,
          8 => Condition::Hi, 9 => Condition::Ls, 10 => Condition::Ge, 11 => Condition::Lt,
          12 => Condition::Gt, 13 => Condition::Le, 14 => Condition::Al, _ => Condition::Nv,
      };
      let expected = match code {
          0 => z, 1 => !z, 2 => c, 3 => !c, 4 => n, 5 => !n, 6 => v, 7 => !v,
          8 => c && !z, 9 => !(c && !z), 10 => n == v, 11 => n != v,
          12 => (n == v) && !z, 13 => !((n == v) && !z), _ => true,
      };
      let actual = condition_holds(condition, Nzcv { n_flag: n, z_flag: z, c_flag: c, v_flag: v });
      assert_eq!(actual, expected,
          "condition {} with NZCV {}", code, bits);
  }}
}
|});
      execute (Native_compiler.rust ()) ["--edition=2024"; Filename.concat directory "client.rs"; "-o"; executable]
    end else begin
      let interface = List.find (fun (artifact : Native.artifact) -> artifact.role = Interface) candidate.artifacts in
      let unit_name = Filename.remove_extension (Filename.basename source.path) in
      let compiler = Native_compiler.ocaml () in
      let cmi = Filename.concat directory (unit_name ^ ".cmi") and cmo = Filename.concat directory (unit_name ^ ".cmo") in
      execute compiler ["-c"; "-o"; cmi; Filename.concat directory interface.path];
      execute compiler ["-I"; directory; "-c"; "-o"; cmo; Filename.concat directory source.path];
      write "client.ml" ("open " ^ String.capitalize_ascii unit_name ^ "\n" ^ {|let () =
  let conditions = [|EQ; NE; CS; CC; MI; PL; VS; VC; HI; LS; GE; LT; GT; LE; AL; NV|] in
  for bits = 0 to 15 do for code = 0 to 15 do
  let n = bits land 8 <> 0 and z = bits land 4 <> 0
  and c = bits land 2 <> 0 and v = bits land 1 <> 0 in
  let expected = match code with
    | 0 -> z | 1 -> not z | 2 -> c | 3 -> not c | 4 -> n | 5 -> not n | 6 -> v | 7 -> not v
    | 8 -> c && not z | 9 -> not (c && not z) | 10 -> n = v | 11 -> n <> v
    | 12 -> n = v && not z | 13 -> not (n = v && not z) | _ -> true in
  let actual = condition_holds conditions.(code) { n_flag = n; z_flag = z; c_flag = c; v_flag = v } in
  assert (actual = expected)
  done done
|});
      execute compiler ["-I"; directory; "-o"; executable; cmo; Filename.concat directory "client.ml"]
    end;
    execute executable [])
let () =
  run "condition_holds has checked enum and record dispatch and a complete native truth table" (fun () ->
      List.iter (fun profile ->
          let mappings = Presentations.mappings ~backend:(if profile = Compatibility.rust.id then "rust" else "ocaml")
              theory [Presentations.boolean] in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory [root] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let selected = List.find (fun (node : Plan.symbol) -> match node.constant with
              | Kernel.Constant (identity, _) -> String.equal identity.name root | _ -> false) plan.symbols in
          check "registered Boolean instance computation retained" (match selected.normalisation with
              | Some receipt -> List.exists (fun (step : Source_normalisation.instance_evidence) ->
                  String.equal (Ident.to_string step.instance.instance_name) "Data.Boolean.Equality.eq_bool")
                  (Source_normalisation.instance_evidence receipt)
              | None -> false);
          let generated = Generation.build ~registry:Backend.defaults ~target:(target profile) theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          check "selected execution evidence revalidates" (Result.is_ok
              (Functional_program.validate_execution (Option.get generated.functional)));
          let report = Generation.json generated in
          check "native execution is not claimed as a target semantics proof"
            (Graded_wire.Json.member "sourceCertified" report = Graded_wire.Json.Bool true
             && Graded_wire.Json.member "nativeModelChecked" report = Graded_wire.Json.Bool false
             && Graded_wire.Json.member "serializedBytesChecked" report = Graded_wire.Json.Bool false);
          let candidate = Option.get generated.candidate in
          let source = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
          check "truth values are compared by the target's own equality, not through natural indices"
            (List.for_all (fun word -> not (contains source word)) ["Zero"; "Suc"; "index"]);
          client profile candidate) [Compatibility.ocaml.id; Compatibility.rust.id]);
  finish ()
