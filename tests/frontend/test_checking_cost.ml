(* The kernel work of checking each declaration of a few library theories and
   everything they import, against the recorded ledger checking-cost.tsv. The
   work is counted, not timed, so a declaration that has become dearer means
   that its proof or the prover has changed, on any machine. The ledger names
   the declarations that cost more than [floor], and any other may grow only
   as far as one at that floor. GRADED_UPDATE_EXPECTED=1 rewrites the ledger, whose difference then
   shows what an intended change cost. *)

open Graded
open Check

let theories = ["Algebra.Ring.Basic"; "Arithmetic.Natural.Division"; "Data.List.Permutation"; "Sets.Finite.Image"]

let ledger = "frontend/checking-cost.tsv"

(* The work below which a declaration is not recorded, and how much a
   recorded one may grow before it is reported. *)
let floor = 200_000 and slack = 1.5

(* A declaration by its text up to its colon or the end of its line. *)
let title source (range : Source.range) =
  let text = String.sub (Source.text source) range.start (range.stop - range.start) in
  let line = List.hd (String.split_on_char '\n' text) in
  String.trim (List.hd (String.split_on_char ':' line))

let costs () =
  let charged = ref 0 and since = ref 0 and costs = Hashtbl.create 1_000 in
  let pending = ref None in
  let settle () =
    Option.iter (fun key ->
        Hashtbl.replace costs key (!charged - !since + Option.value ~default:0 (Hashtbl.find_opt costs key))) !pending;
    since := !charged in
  let on_progress ({document; next; _} : Theory_document.progress) =
    settle ();
    pending := Option.map (fun (range : Source.range) ->
        Theory_name.to_string document.name ^ "\t" ^ title range.source range) next in
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read = Graded_editor.Workspace.read workspace in
  let loader = ref (Theory_loader.create (Foundation.create (Bootstrap.create ()))) in
  (* Progress is that of the requested theory, so each is requested once its
     imports are loaded, and its own commands are then all that is checked. *)
  let requested = Hashtbl.create 200 in
  let rec request name =
    if not (Hashtbl.mem requested name) then begin
      Hashtbl.add requested name ();
      let document = match read name with
        | Ok source -> success (parse_theory source)
        | Error message -> failwith message in
      List.iter (fun (import : Theory_syntax.import) -> request import.path) document.imports;
      Work_budget.with_limit ~steps:max_int ~poll:(fun () -> incr charged) (fun () ->
          since := !charged;
          loader := fst (success (Theory_loader.load ~jobs:1 ~on_progress !loader ~read name)))
    end in
  request Namespace.prelude;
  List.iter (fun name -> request (Theory_name.of_string name)) theories;
  costs

let recorded () =
  In_channel.with_open_text ledger In_channel.input_lines
  |> List.map (fun line -> match String.rindex_opt line '\t' with
      | Some tab -> String.sub line 0 tab, int_of_string (String.sub line (tab + 1) (String.length line - tab - 1))
      | None -> failwith (ledger ^ " has a line without a cost: " ^ line))

let () =
  run "no declaration has become much dearer to check" (fun () ->
      let costs = costs () in
      let dear = List.sort compare (Hashtbl.fold (fun key cost dear ->
          if cost > floor then (key, cost) :: dear else dear) costs []) in
      measure "%d declarations, %d of them above %d; %d in all" (Hashtbl.length costs) (List.length dear) floor
        (Hashtbl.fold (fun _ cost total -> cost + total) costs 0);
      check "the theories have declarations" (Hashtbl.length costs > 500);
      if Sys.getenv_opt "GRADED_UPDATE_EXPECTED" = Some "1" then
        Out_channel.with_open_text ledger (fun channel ->
            List.iter (fun (key, cost) -> Printf.fprintf channel "%s\t%d\n" key cost) dear)
      else
        let recorded = recorded () in
        List.iter (fun (key, cost) ->
            let allowed = match List.assoc_opt key recorded with
              | Some before -> int_of_float (slack *. float_of_int before)
              | None -> int_of_float (slack *. float_of_int floor) in
            check (Printf.sprintf "%s costs %d, where at most %d is allowed; make its proof cheaper, or record an \
                                   intended change with GRADED_UPDATE_EXPECTED=1 opam exec -- \
                                   ../_build/default/tests/test_checking_cost.exe, from tests/" key cost allowed)
              (cost <= allowed)) dear);
  finish ()
