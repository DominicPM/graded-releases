(** Scaling of [sat] on Boolean circuits written with [let]. *)
open Graded
module Json = Graded_wire.Json

type options = {families : string list; sizes : int list; timeout : float; output : string option}

let chain size =
  let signal k = Printf.sprintf "a%d" k in
  let bindings = List.init size (fun index ->
      let k = index + 1 in
      if k = 1 then "let a1 = (x && y) || z in"
      else Printf.sprintf "let %s = %s && notb (%s && x) in" (signal k) (signal (k - 1)) (signal (k - 1))) in
  String.concat "\n    " bindings ^ Printf.sprintf "\n    notb (%s && x)" (signal size)

let ladder size =
  let a k = if k = 0 then "x" else Printf.sprintf "a%d" k
  and b k = if k = 0 then "y" else Printf.sprintf "b%d" k
  and c k = if k = 0 then "z" else Printf.sprintf "c%d" k in
  let bindings = List.init size (fun index ->
      let k = index + 1 and j = index in
      Printf.sprintf "let %s = (if %s then %s else %s) in let %s = %s || %s in let %s = %s && %s in"
        (a k) (a j) (b j) (c j) (b k) (a j) (b j) (c k) (a j) (c j)) in
  String.concat "\n    " bindings ^
  Printf.sprintf "\n    (if %s then %s || %s || %s else notb %s)" (a size) (a size) (b size) (c size) (a size)

let carry size =
  let a k = Printf.sprintf "a%d" k and b k = Printf.sprintf "b%d" k in
  let c k = Printf.sprintf "c%d" k and d k = if k = 0 then "c0" else Printf.sprintf "d%d" k in
  let bindings = List.init size (fun j ->
      let k = j + 1 in
      Printf.sprintf "let %s = (%s && %s) || (%s && (%s XOR %s)) in let %s = (%s && %s) || (%s && %s) || (%s && %s) in"
        (c k) (a j) (b j) (c j) (a j) (b j) (d k) (a j) (b j) (a j) (d j) (b j) (d j)) in
  String.concat "\n    " bindings ^ Printf.sprintf "\n    (if %s then %s else notb %s)" (c size) (d size) (d size)

(* The lookahead adder of Logic.Propositional.Circuit.Adder against the
   ripple-carry reference, line by line, with the sums bound as records. *)
let adder =
  let agree left right = Printf.sprintf "(if %s then %s else notb %s)" left right right in
  let line k = agree (Printf.sprintf "line%d (digits s)" k) (Printf.sprintf "line%d (digits t)" k) in
  "let s = ripple_add x y c in let t = lookahead_add x y c in\n    " ^
  String.concat " &&\n    " (List.init 4 line @ [agree "carry_out s" "carry_out t"])

(* The inputs of a family's circuit and its body. *)
let statement family size = match family with
  | "chain" -> "x y z : bool", chain size
  | "ladder" -> "x y z : bool", ladder size
  | "carry" ->
      String.concat " " (List.init size (Printf.sprintf "a%d") @ List.init size (Printf.sprintf "b%d") @ ["c0"])
      ^ " : bool", carry size
  | "adder" -> "x y : nibble\n    and c : bool", adder
  | _ -> invalid_arg ("unknown circuit family " ^ family)

let theory_text name family size =
  let inputs, body = statement family size in
  Printf.sprintf {|theory %s where

open import Data.Boolean.Basic
open import Data.Boolean.Bitwise
open import Function.Basic
open import Logic.Propositional.Circuit.Adder

lemma circuit:
  fixes %s
  shows lift (%s)
by %s
|} name inputs body (if family = "carry" then "(sat (fuel 1000000) (work 50000000))" else "sat")

let check root (family, size) =
  let name = Printf.sprintf "Circuit%s%d" (String.capitalize_ascii family) size in
  let text = theory_text name family size in
  let foundation = Foundation.create (Bootstrap.create ()) in
  let workspace = Graded_editor.Workspace.create root in
  let theory = Theory_name.of_string name in
  let source = Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text in
  let read requested = if requested = theory then Ok source else Graded_editor.Workspace.read workspace requested in
  let steps = ref 0 in
  let started = Unix.gettimeofday () in
  let outcome = Theory_loader.load ~jobs:1 ~on_steps:(fun used -> steps := used)
      (Theory_loader.create foundation) ~read theory in
  let seconds = Unix.gettimeofday () -. started in
  let result = match outcome with
    | Ok _ -> ["proved", Json.Bool true]
    | Error diagnostic -> ["proved", Json.Bool false; "diagnostic", Json.String (Diagnostic.to_string diagnostic)] in
  Json.Object (["family", Json.String family; "size", Json.integer size] @ result @
               ["seconds", Json.Number (Printf.sprintf "%.3f" seconds); "steps", Json.integer !steps])

let usage () =
  prerr_endline "usage: circuit_bench.exe [--family F]... [--sizes N,N,...] [--timeout S] [--output FILE] LIBRARY_ROOT";
  exit 2

let () =
  let rec parse options = function
    | "--family" :: family :: rest -> parse {options with families = options.families @ [family]} rest
    | "--sizes" :: sizes :: rest ->
        parse {options with sizes = List.map int_of_string (String.split_on_char ',' sizes)} rest
    | "--timeout" :: seconds :: rest -> parse {options with timeout = float_of_string seconds} rest
    | "--output" :: path :: rest -> parse {options with output = Some path} rest
    | [root] when String.length root > 0 && root.[0] <> '-' -> options, root
    | _ -> usage () in
  let options, root = parse {families = []; sizes = [2; 6; 12; 14; 20; 30; 60; 100]; timeout = 300.; output = None}
      (List.tl (Array.to_list Sys.argv)) in
  let families = if options.families = [] then ["chain"; "ladder"; "carry"; "adder"] else options.families in
  let channel = match options.output with Some path -> open_out path | None -> stdout in
  let inputs = List.concat_map (fun family ->
      if family = "adder" then [family, 4] else List.map (fun size -> family, size) options.sizes) families in
  Printf.eprintf "%-8s %6s %-7s %10s %12s\n%!" "family" "size" "proved" "seconds" "steps";
  Bench_pool.run ~jobs:1 ~limit:(Bench_pool.Wall options.timeout) ~task:(check root)
    ~on_result:(fun (family, size) record ->
        let record = match record with
          | Json.Object fields when not (List.mem_assoc "family" fields) ->
              Json.Object (["family", Json.String family; "size", Json.integer size] @ fields)
          | record -> record in
        output_string channel (Json.encode record ^ "\n");
        flush channel;
        let field name = match Json.member_opt name record with
          | Some (Json.Bool value) -> string_of_bool value
          | Some (Json.Number value) -> value
          | Some (Json.String value) -> value
          | _ -> "-" in
        Printf.eprintf "%-8s %6d %-7s %10s %12s\n%!" family size
          (match Json.member_opt "answer" record with Some (Json.String answer) -> answer | _ -> field "proved")
          (field "seconds") (field "steps"))
    inputs;
  if options.output <> None then close_out channel
