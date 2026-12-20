(* Hash-consed sets against Stdlib's sets of integers, with a hash that
   spreads the elements, with one that sends them all to one leaf, and
   across domains, whose hash-consing tables are not shared. *)

open Check
module Model = Set.Make (Int)

module Spread = Hashed_set.Make (struct
  type t = int
  let compare = Int.compare
  let hash = Hashtbl.hash
  let check _ _ = ()
end)

(* A hash with the sign bit set on half the elements, which the prefix
   tree's branching-bit order must not see. *)
module Signed = Hashed_set.Make (struct
  type t = int
  let compare = Int.compare
  let hash x = if x land 1 = 0 then Hashtbl.hash x lor min_int else Hashtbl.hash x
  let check _ _ = ()
end)

module Colliding = Hashed_set.Make (struct
  type t = int
  let compare = Int.compare
  let hash _ = 0
  let check _ _ = ()
end)

(* Pairs that may not share a key, with keys that partly collide. *)
exception Clash of int

module Keyed = Hashed_set.Make (struct
  type t = int * int
  let compare (k, v) (k', v') = match Int.compare k k' with 0 -> Int.compare v v' | c -> c
  let hash (k, _) = k mod 3
  let check (k, _) (k', _) = if k = k' then raise (Clash k)
end)

let show list = "[" ^ String.concat "; " (List.map string_of_int list) ^ "]"

module Against (S : Hashed_set.S with type elt = int) = struct
  let agree name model set = check_eq name ~show (Model.elements model) (S.elements set)

  let run label state =
    let draw () = List.init (Random.State.int state 24) (fun _ -> Random.State.int state 40) in
    for _ = 1 to 400 do
      let xs = draw () and ys = draw () in
      let a = S.of_list xs and b = S.of_list ys in
      let ma = Model.of_list xs and mb = Model.of_list ys in
      let x = Random.State.int state 40 in
      agree (label ^ ": of_list " ^ show xs) ma a;
      agree (label ^ ": union") (Model.union ma mb) (S.union a b);
      agree (label ^ ": remove") (Model.remove x ma) (S.remove x a);
      agree (label ^ ": add") (Model.add x ma) (S.add x a);
      check (label ^ ": mem") (Model.mem x ma = S.mem x a);
      check (label ^ ": subset") (Model.subset ma mb = S.subset a b);
      check (label ^ ": equal") (Model.equal ma mb = S.equal a b);
      check (label ^ ": is_empty") (Model.is_empty ma = S.is_empty a);
      check_eq (label ^ ": difference") ~show (Model.elements (Model.diff ma mb)) (List.sort Int.compare (S.difference a b));
      check (label ^ ": fold") (S.fold ( + ) a 0 = Model.fold ( + ) ma 0);
      check (label ^ ": exists") (S.exists (fun y -> y = x) a = Model.mem x ma);
      (* The results that leave a set as it is return it, physically. *)
      let ab = S.union a b in
      check (label ^ ": a union containing its argument is the argument") (S.union ab a == ab && S.union a ab == ab);
      check (label ^ ": a union of a set with itself is the set") (S.union a a == a);
      check (label ^ ": adding a member is the set") (not (S.mem x a) || S.add x a == a);
      check (label ^ ": removing a non-member is the set") (S.mem x a || S.remove x a == a);
      (* Equal sets built in different orders have one shape. *)
      check (label ^ ": built in reverse, equal") (S.equal a (S.of_list (List.rev xs)))
    done
end

module Spread_test = Against (Spread)
module Colliding_test = Against (Colliding)
module Signed_test = Against (Signed)

let () =
  run "hashed sets agree with Stdlib's sets" (fun () -> Spread_test.run "spread" (random_state [| 31 |]));
  run "hashed sets agree with Stdlib's sets when every hash collides" (fun () ->
      Colliding_test.run "colliding" (random_state [| 32 |]));
  run "hashed sets agree with Stdlib's sets when hashes are negative" (fun () ->
      Signed_test.run "signed" (random_state [| 38 |]));
  run "equal sets built in two domains are equal by content" (fun () ->
      let state = random_state [| 33 |] in
      for _ = 1 to 50 do
        let xs = List.init (Random.State.int state 30) (fun _ -> Random.State.int state 60) in
        let ys = List.init (Random.State.int state 30) (fun _ -> Random.State.int state 60) in
        let here = Spread.of_list xs and colliding_here = Colliding.of_list xs in
        let there, colliding_there, other = Domain.join (Domain.spawn (fun () ->
            Spread.of_list (List.rev xs), Colliding.of_list (List.rev xs), Spread.of_list ys)) in
        check "equal across domains" (Spread.equal here there && Colliding.equal colliding_here colliding_there);
        check "each contains the other" (Spread.subset here there && Spread.subset there here);
        check_eq "a union across domains" ~show
          (Model.elements (Model.union (Model.of_list xs) (Model.of_list ys))) (Spread.elements (Spread.union here other));
        check "nothing is missing across domains" (Spread.difference here there = [] && Spread.difference there here = []);
        check "membership across domains" (List.for_all (fun x -> Spread.mem x there) xs)
      done);
  (* Sets built in another domain share no nodes with those built here, so
     a union of them compares by content throughout: of equal sets, of a set
     and a subset, and of sets that overlap. *)
  run "a union across domains is the argument containing the other" (fun () ->
      let state = random_state [| 35 |] in
      let module Across (S : Hashed_set.S with type elt = int) = struct
        let run label =
          for _ = 1 to 200 do
            let xs = List.init (Random.State.int state 40) (fun _ -> Random.State.int state 80) in
            let ys = match Random.State.int state 3 with
              | 0 -> xs
              | 1 -> List.filter (fun _ -> Random.State.bool state) xs
              | _ -> List.init (Random.State.int state 40) (fun _ -> Random.State.int state 80) in
            let here = S.of_list xs and mine = S.of_list ys in
            let there, theirs = Domain.join (Domain.spawn (fun () -> S.of_list (List.rev xs), S.of_list (List.rev ys))) in
            let model = Model.union (Model.of_list xs) (Model.of_list ys) in
            List.iter (fun (name, s, t) ->
                let union = S.union s t in
                check_eq (label ^ ": " ^ name) ~show (Model.elements model) (S.elements union);
                if S.subset t s then check (label ^ ": " ^ name ^ " containing the second is the first") (union == s)
                else if S.subset s t then check (label ^ ": " ^ name ^ " containing the first is the second") (union == t))
              ["a union of a set from here and one from there", here, theirs;
               "a union of a set from there and one from here", there, mine;
               "a union of sets from here", here, mine]
          done
      end in
      let module Spread_across = Across (Spread) in
      let module Colliding_across = Across (Colliding) in
      Spread_across.run "spread";
      Colliding_across.run "colliding";
      for _ = 1 to 200 do
        let draw () = List.sort_uniq compare (List.init (Random.State.int state 6) (fun _ ->
            (Random.State.int state 8, Random.State.int state 2))) in
        let consistent pairs = List.for_all (fun (k, v) -> List.for_all (fun (k', v') -> k <> k' || v = v') pairs) pairs in
        let xs = draw () and ys = draw () in
        if consistent xs && consistent ys then
          let there = Domain.join (Domain.spawn (fun () -> Keyed.of_list ys)) in
          let refused = match Keyed.union (Keyed.of_list xs) there with
            | _ -> false
            | exception Clash _ -> true in
          check "a union across domains is refused exactly when two of its elements clash"
            (refused = not (consistent (xs @ ys)))
      done);
  run "a union refuses the pairs its elements check" (fun () ->
      let state = random_state [| 34 |] in
      for _ = 1 to 400 do
        let draw () = List.sort_uniq compare (List.init (Random.State.int state 6) (fun _ ->
            (Random.State.int state 8, Random.State.int state 2))) in
        let consistent pairs = List.for_all (fun (k, v) -> List.for_all (fun (k', v') -> k <> k' || v = v') pairs) pairs in
        let xs = draw () and ys = draw () in
        if consistent xs && consistent ys then
          let clashes = not (consistent (xs @ ys)) in
          let refused = match Keyed.union (Keyed.of_list xs) (Keyed.of_list ys) with
            | _ -> false
            | exception Clash _ -> true in
          check "a union is refused exactly when two of its elements clash" (refused = clashes)
      done);
  finish ()
