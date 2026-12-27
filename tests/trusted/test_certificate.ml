(* Certificates against a naive model: finite maps from keys to stamps kept
   as sorted association lists.  Names are drawn from a small pool that
   includes names with equal hashes, stamps from a small range so that
   conflicts arise, and some certificates are built in another domain,
   whose hash-consing table is not this one's. *)

open Check

let compare_key left right =
  let rank = function Certificate.Type_name _ -> 0 | Constant_name _ -> 1 | Axiom_name _ -> 2 in
  let name = function Certificate.Type_name n | Constant_name n | Axiom_name n -> n in
  match Int.compare (rank left) (rank right) with 0 -> String.compare (name left) (name right) | c -> c

let show_key key = Certificate.describe key

(* Two distinct names with one hash, found by a deterministic search. *)
let colliding =
  let seen = Hashtbl.create 100_000 in
  let rec search i =
    let name = "n" ^ string_of_int i in
    let hash = Hashtbl.hash name in
    match Hashtbl.find_opt seen hash with
    | Some other -> (other, name)
    | None -> Hashtbl.add seen hash name; search (i + 1) in
  search 0

let names = [ "nat"; "prop"; "pair"; "x"; ""; fst colliding; snd colliding ]

type model = (Certificate.key * int) list

exception Model_conflict

let model_add key stamp (model : model) =
  match List.assoc_opt key model with
  | Some old when old = stamp -> model
  | Some _ -> raise Model_conflict
  | None -> List.sort (fun (a, _) (b, _) -> compare_key a b) ((key, stamp) :: model)

let model_union (left : model) right = List.fold_left (fun acc (key, stamp) -> model_add key stamp acc) left right

let model_subset (left : model) right =
  List.for_all (fun (key, stamp) -> List.assoc_opt key right = Some stamp) left

let random_entries state =
  let key () =
    let name = List.nth names (Random.State.int state (List.length names)) in
    match Random.State.int state 3 with
    | 0 -> Certificate.Type_name name
    | 1 -> Constant_name name
    | _ -> Axiom_name name in
  List.init (Random.State.int state 6) (fun _ -> key (), 1 + Random.State.int state 2)

(* A certificate and its model from entries, or none where the entries
   conflict among themselves. *)
let build entries =
  match List.fold_left (fun acc (key, stamp) -> model_add key stamp acc) [] entries with
  | exception Model_conflict -> None
  | model ->
      let certificate = List.fold_left (fun acc (key, stamp) ->
          Certificate.union acc (Certificate.singleton key stamp)) Certificate.empty entries in
      Some (certificate, model)

let show_model model = "{" ^ String.concat ", " (List.map (fun (k, s) -> show_key k ^ "↦" ^ string_of_int s) model) ^ "}"

let () =
  run "colliding names" (fun () ->
      let a, b = colliding in
      check "the search found two names" (not (String.equal a b) && Hashtbl.hash a = Hashtbl.hash b);
      let left = Certificate.singleton (Constant_name a) 1 and right = Certificate.singleton (Constant_name b) 2 in
      let both = Certificate.union left right in
      check "colliding names are kept apart" (Certificate.subset left both && Certificate.subset right both);
      check "neither contains the other" (not (Certificate.subset both left) && not (Certificate.subset both right));
      check "the difference names the other" (match Certificate.difference both left with
          | [ Constant_name name ] -> String.equal name b | _ -> false));
  run "laws against the naive model" (fun () ->
      let state = random_state [| 2026; 10; 4 |] in
      let counterexamples = ref [] and conflicts = ref 0 and checked = ref 0 in
      let law name models holds =
        if not holds then counterexamples := (name ^ ": " ^ String.concat " , " (List.map show_model models)) :: !counterexamples in
      (* Half the samples are built in another domain. *)
      let samples = List.init 600 (fun i ->
          let entries = random_entries state in
          if i mod 2 = 0 then build entries else Domain.join (Domain.spawn (fun () -> build entries))) in
      let samples = List.filter_map Fun.id samples |> Array.of_list in
      let pick () = samples.(Random.State.int state (Array.length samples)) in
      for _ = 1 to 3000 do
        let (a, ma) = pick () and (b, mb) = pick () and (c, mc) = pick () in
        incr checked;
        law "subset agrees with the model" [ ma; mb ] (Certificate.subset a b = model_subset ma mb);
        law "equality agrees with the model" [ ma; mb ]
          (Certificate.equal a b = (model_subset ma mb && model_subset mb ma));
        law "difference agrees with the model" [ ma; mb ]
          (List.equal (fun x y -> compare_key x y = 0)
             (List.sort compare_key (Certificate.difference a b))
             (List.filter_map (fun (key, stamp) -> if List.assoc_opt key mb = Some stamp then None else Some key) ma));
        (match model_union ma mb with
         | exception Model_conflict ->
             incr conflicts;
             law "a conflict is reported" [ ma; mb ]
               (match Certificate.union a b with _ -> false | exception Certificate.Conflict _ -> true)
         | mab ->
             let ab = Certificate.union a b in
             law "union contains both sides" [ ma; mb ] (Certificate.subset a ab && Certificate.subset b ab);
             law "union has exactly the model's entries" [ ma; mb ]
               (List.is_empty (Certificate.difference ab (Certificate.union a b))
                && List.length (Certificate.difference ab Certificate.empty) = List.length mab);
             law "union is commutative" [ ma; mb ] (Certificate.equal ab (Certificate.union b a));
             law "union is idempotent" [ ma ] (Certificate.equal (Certificate.union a a) a);
             law "a containing side is returned itself" [ ma; mb ]
               (not (model_subset mb ma) || ab == a);
             (match model_union mab mc with
              | exception Model_conflict -> ()
              | _ ->
                  law "union is associative" [ ma; mb; mc ]
                    (Certificate.equal (Certificate.union ab c) (Certificate.union a (Certificate.union b c)))))
      done;
      check "the sample exercises conflicts" (!conflicts > 100);
      check "the sample exercises agreement" (!checked - !conflicts > 1000);
      check_eq "no counterexamples" ~show:(String.concat "\n    ") [] (List.rev !counterexamples));
  run "the memo of unions agrees with the union it replaces" (fun () ->
      (* The kernel's former path: inclusion either way, else the union. *)
      let reference a b =
        if Certificate.subset b a then a else if Certificate.subset a b then b else Certificate.union a b in
      let state = random_state [| 2026; 12; 26 |] in
      let samples = List.init 160 (fun i ->
          let entries = random_entries state in
          if i mod 3 = 0 then Domain.join (Domain.spawn (fun () -> build entries)) else build entries) in
      let samples = List.filter_map Fun.id samples |> List.map fst |> Array.of_list in
      let pick () = samples.(Random.State.int state (Array.length samples)) in
      let disagreements = ref 0 and conflicts = ref 0 and repeats = ref 0 in
      (* One set forces every pair to compete for four ways; 2048 is the
         kernel's size. *)
      List.iter (fun sets ->
          let memo = Certificate.Memo.create ~sets in
          let seen = Hashtbl.create 64 in
          for round = 1 to 20_000 do
            let a = pick () and b = pick () in
            let key = (Certificate.digest a, Certificate.digest b) in
            if Hashtbl.mem seen key then incr repeats else Hashtbl.add seen key ();
            (match reference a b with
             | exception Certificate.Conflict expected ->
                 incr conflicts;
                 (match Certificate.Memo.union memo a b with
                  | _ -> incr disagreements
                  | exception Certificate.Conflict key -> if compare_key key expected <> 0 then incr disagreements)
             | expected ->
                 let union = Certificate.Memo.union memo a b in
                 let same = if expected == a || expected == b then union == expected else Certificate.equal union expected in
                 if not same then incr disagreements);
            if round mod 5000 = 0 then Certificate.Memo.clear memo
          done) [ 1; 2; 2048 ];
      check "the sample exercises conflicts" (!conflicts > 100);
      check "the sample repeats pairs, so that the memo answers" (!repeats > 10_000);
      check_eq "no disagreements" ~show:string_of_int 0 !disagreements);
  run "axiom dependencies are the axiom entries, by name" (fun () ->
      check "an empty certificate has no axiom names" (Certificate.axiom_dependencies Certificate.empty = []);
      let certificate = List.fold_left (fun result (key, stamp) -> Certificate.union result (Certificate.singleton key stamp))
          Certificate.empty
          [ Certificate.Constant_name "z", 1; Type_name "a", 2; Axiom_name "z", 3; Axiom_name "a", 4 ] in
      check "only axiom entries are returned, sorted by actual name" (Certificate.axiom_dependencies certificate = [ "a"; "z" ]));
  finish ()
