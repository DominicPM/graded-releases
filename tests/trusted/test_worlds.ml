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

(* The implementation the bit set replaced, kept as the oracle: a world is a
   point of the rectangle or [Ch], and the order, join and sorting order are
   computed from the ranks of the coordinates.  [code] is the number by which
   the kernel recorded a grade in fingerprints and images. *)
module Oracle = struct
  type t = Below of World.level * World.choice | Ch

  let levels = World.[ I; Kp; W; D; Sm; C; C_bpi ]
  let choices = World.[ Plain; Cc; Dc ]
  let all = List.concat_map (fun l -> List.map (fun c -> Below (l, c)) choices) levels @ [ Ch ]

  let level_rank = function World.I -> 0 | Kp -> 1 | W -> 2 | D -> 3 | Sm -> 4 | C -> 5 | C_bpi -> 6
  let choice_rank = function World.Plain -> 0 | Cc -> 1 | Dc -> 2
  let max_level a b = if level_rank a >= level_rank b then a else b
  let max_choice a b = if choice_rank a >= choice_rank b then a else b

  let equal a b = match a, b with
    | Below (l, c), Below (m, d) -> level_rank l = level_rank m && choice_rank c = choice_rank d
    | Ch, Ch -> true
    | Below _, Ch | Ch, Below _ -> false

  let compare a b = match a, b with
    | Below (l, c), Below (m, d) ->
        (match Int.compare (level_rank l) (level_rank m) with 0 -> Int.compare (choice_rank c) (choice_rank d) | n -> n)
    | Ch, Ch -> 0
    | Ch, Below _ -> -1
    | Below _, Ch -> 1

  let leq a b = match a, b with
    | _, Ch -> true
    | Ch, Below _ -> false
    | Below (l, c), Below (l', c') -> level_rank l <= level_rank l' && choice_rank c <= choice_rank c'

  let join a b = match a, b with
    | Ch, _ -> a
    | _, Ch -> b
    | Below (l, c), Below (l', c') ->
        if leq b a then a else if leq a b then b else Below (max_level l l', max_choice c c')

  let code = function Ch -> 21 | Below (l, c) -> level_rank l * 3 + choice_rank c

  let named = [ World.intuitionistic, Below (I, Plain); World.kreisel_putnam, Below (Kp, Plain);
                World.weak_excluded_middle, Below (W, Plain); World.prelinearity, Below (D, Plain);
                World.smetanich, Below (Sm, Plain); World.classical, Below (C, Plain);
                World.countable_choice, Below (I, Cc); World.dependent_choice, Below (I, Dc);
                World.boolean_prime_ideal, Below (C_bpi, Plain); World.choice, Ch ]
end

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
  run "the worlds agree with the oracle on every world and every pair" (fun () ->
      let pairs = List.combine World.all Oracle.all in
      let label world = World_name.name world in
      let image oracle =
        match List.filter (fun (_, other) -> Oracle.equal oracle other) pairs with
        | [ (world, _) ] -> Some world
        | [] | _ :: _ -> None in
      check "twenty-two worlds on each side" (List.length World.all = 22 && List.length Oracle.all = 22);
      List.iter (fun (world, oracle) ->
          check ("the coordinates of " ^ label world ^ " are the oracle's")
            (match World.coordinates world, oracle with
             | Some (level, choice), Oracle.Below (level', choice') ->
                 level = level' && choice = choice' && World.equal (World.make level choice) world
             | None, Oracle.Ch -> true
             | Some _, Oracle.Ch | None, Oracle.Below _ -> false);
          check ("the position of " ^ label world ^ " is the kernel's old grade code") (World.index world = Oracle.code oracle))
        pairs;
      List.iter (fun (world, oracle) ->
          check ("the named world " ^ label world ^ " is the oracle's") (image oracle = Some world)) Oracle.named;
      List.iter (fun (a, oa) ->
          List.iter (fun (b, ob) ->
              let name = label a ^ ", " ^ label b in
              check ("equal " ^ name) (World.equal a b = Oracle.equal oa ob);
              check ("compare " ^ name) (Int.compare (World.compare a b) 0 = Int.compare (Oracle.compare oa ob) 0);
              check ("leq " ^ name) (World.leq a b = Oracle.leq oa ob);
              let join = World.join a b in
              check ("the join of " ^ name ^ " is a world") (List.exists (World.equal join) World.all);
              check ("join " ^ name) (image (Oracle.join oa ob) = Some join)) pairs) pairs);
  run "positions, coordinates and the sorting order" (fun () ->
      List.iteri (fun position world ->
          check ("the position of " ^ World_name.name world ^ " reads back")
            (World.index world = position && World.of_index position = Some world);
          check ("the coordinates of " ^ World_name.name world ^ " read back")
            (match World.coordinates world with
             | Some (level, choice) -> World.equal (World.make level choice) world
             | None -> World.equal world World.choice)) World.all;
      check "no world sits outside positions 0 to 21" (World.of_index (-1) = None && World.of_index 22 = None);
      check "Ch has no coordinates" (World.coordinates World.choice = None);
      check "Ch sorts first, then the rest in their listed order"
        (List.equal World.equal (List.sort World.compare World.all)
           (World.choice :: List.filter (fun world -> not (World.equal world World.choice)) World.all)));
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
