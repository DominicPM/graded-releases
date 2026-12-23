(* The named order against the thirty-three Hasse edges of Figure 1,
   reconstructed independently of the implementation's coordinates. *)

open Graded
open Kernel
open Check


let covers =
  [ ("I", "Kp"); ("Kp", "W"); ("W", "D"); ("D", "Sm"); ("Sm", "C"); ("C", "C+BPI");
    ("I+Cc", "Kp+Cc"); ("Kp+Cc", "W+Cc"); ("W+Cc", "D+Cc"); ("D+Cc", "Sm+Cc"); ("Sm+Cc", "C+Cc");
    ("C+Cc", "C+Cc+BPI"); ("I+Dc", "Kp+Dc"); ("Kp+Dc", "W+Dc"); ("W+Dc", "D+Dc"); ("D+Dc", "Sm+Dc");
    ("Sm+Dc", "C+Dc"); ("C+Dc", "C+Dc+BPI"); ("I", "I+Cc"); ("I+Cc", "I+Dc"); ("Kp", "Kp+Cc");
    ("Kp+Cc", "Kp+Dc"); ("W", "W+Cc"); ("W+Cc", "W+Dc"); ("D", "D+Cc"); ("D+Cc", "D+Dc");
    ("Sm", "Sm+Cc"); ("Sm+Cc", "Sm+Dc"); ("C", "C+Cc"); ("C+Cc", "C+Dc"); ("C+BPI", "C+Cc+BPI");
    ("C+Cc+BPI", "C+Dc+BPI"); ("C+Dc+BPI", "Ch") ]

let labels = List.map World_name.name World.all

(* Reflexive-transitive closure of the covers. *)
let order =
  let rel = Hashtbl.create 64 in
  List.iter (fun l -> Hashtbl.replace rel (l, l) ()) labels;
  List.iter (fun c -> Hashtbl.replace rel c ()) covers;
  List.iter
    (fun m ->
      List.iter
        (fun a -> List.iter (fun b -> if Hashtbl.mem rel (a, m) && Hashtbl.mem rel (m, b) then Hashtbl.replace rel (a, b) ()) labels)
        labels)
    labels;
  fun a b -> Hashtbl.mem rel (World_name.name a, World_name.name b)

let () =
  run "labels" (fun () ->
      check "twenty-two worlds" (List.length World.all = 22 && List.length (List.sort_uniq compare labels) = 22);
      check "thirty-three covers" (List.length covers = 33);
      List.iter (fun (a, b) -> check ("cover " ^ a ^ " < " ^ b) (List.mem a labels && List.mem b labels)) covers);
  run "stable names" (fun () ->
      List.iter (fun world ->
          check_eq ("the name of " ^ World_name.name world ^ " reads back") ~show:(fun w -> Option.fold ~none:"none" ~some:World_name.name w)
            (Some world) (World_name.of_name (World_name.name world))) World.all;
      check_eq "names are distinct" ~show:string_of_int (List.length World.all)
        (List.length (List.sort_uniq compare (List.map World_name.name World.all)));
      check "an unknown name reads as nothing" (World_name.of_name "Q" = None));
  run "order, joins and lifts" (fun () ->
      let base = Logic.truth in
      List.iter
        (fun a ->
          let source = lift (a) base in
          List.iter
            (fun b ->
              let name = World_name.name a ^ " <= " ^ World_name.name b in
              check name (World.leq a b = order a b);
              (if order a b then check ("lift " ^ name) (World.equal (grade (lift (b) source)) (b))
               else refused_by_kernel ("no lift " ^ name) "lift: the target grade is not above the theorem's grade" (fun () -> lift (b) source));
              let j = World.join a b in
              check ("the join of " ^ name ^ " is an upper bound") (order a j && order b j);
              List.iter (fun c ->
                  if order a c && order b c then
                    check ("the join of " ^ name ^ " is below " ^ World_name.name c) (order j c)) World.all;
              check ("the join of " ^ name ^ " commutes, is idempotent and is one of its arguments where they are comparable")
                (World.equal j (World.join b a) && World.equal (World.join a a) a
                 && (not (order a b) || World.equal j b) && (not (order b a) || World.equal j a)))
            World.all)
        World.all);
  finish ()
