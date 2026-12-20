let () =
  match Util.merge_uniq ~compare:Stdlib.compare [] [] with
  | [] -> ()
  | _ -> failwith "merge_uniq [] []"

let () =
  match Util.merge_uniq ~compare:Stdlib.compare [7] [7] with
  | [7] -> ()
  | _ -> failwith "merge_uniq [7] [7]"

let () =
  match Util.merge_uniq ~compare:Stdlib.compare [7] [] with
  | [7] -> ()
  | _ -> failwith "merge_uniq [7] []"

let () =
  match Util.merge_uniq ~compare:Stdlib.compare [] [7] with
  | [7] -> ()
  | _ -> failwith "merge_uniq [] [7]"
