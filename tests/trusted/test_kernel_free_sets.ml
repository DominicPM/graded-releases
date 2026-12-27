(** Cache ownership must not change free-variable or nominal-identity semantics. *)
open Graded
open Kernel
open Check

let root value =
  let bound = make_variable ("bound", type_of value) in
  make_application (make_abstraction (bound, bound), value)

let collect () = Gc.full_major (); Gc.full_major ()

(* The cache holds its terms until they are evicted or the domain forgets
   its caches, as an idle worker does. *)
let forget_and_collect () = forget_caches (); collect ()

let () =
  run "live free-set entries preserve their exact listed value" (fun () ->
      let variable = make_variable ("live", prop_type) in
      let term = root variable in
      let listed = free_set term in
      collect ();
      check "a live key retains the same memoised list" (free_set term == listed);
      check "the free-variable meaning remains exact"
        (List.equal term_equal listed [variable] && List.equal term_equal (free_variables term) [variable]));

  run "colliding entries never answer for another physical key" (fun () ->
      let buckets = Hashtbl.create 128 in
      let rec find index =
        if index > 4096 then failwith "pigeonhole collision was not found";
        let variable = make_variable ("collision_" ^ string_of_int index, prop_type) in
        let term = root variable in
        let slot = term_hash term mod 4096 in
        match Hashtbl.find_opt buckets slot with
        | Some first -> first, (term, variable)
        | None -> Hashtbl.add buckets slot (term, variable); find (index + 1) in
      let (first, x), (second, y) = find 0 in
      check "the regression uses distinct keys in one bounded cache slot"
        (first != second && term_hash first mod 4096 = term_hash second mod 4096);
      List.iter (fun (term, variable) ->
          check "eviction or collision recomputes the right set"
            (List.equal term_equal (free_set term) [variable]))
        [first, x; second, y; first, x; second, y]);

  run "dead open terms release their cached free-variable graphs" (fun () ->
      let weak = Weak.create 2 in
      let[@inline never] populate index listed =
        let variable = make_variable ("dead_" ^ string_of_int index ^ String.make 65536 'x', prop_type) in
        Weak.set weak index (Some variable);
        let term = root variable in
        if listed then ignore (free_set term) else ignore (free_variables term) in
      populate 0 false;
      populate 1 true;
      forget_and_collect ();
      check "ordered and listed free-set cache data die with their key once forgotten"
        (not (Weak.check weak 0) && not (Weak.check weak 1)));

  run "dead cache entries release nominal declaration graphs" (fun () ->
      let types = Weak.create 1 and variables = Weak.create 1 in
      let[@inline never] populate () =
        let name = "Cache.Nominal" ^ String.make 65536 'N' in
        let signature = empty_type Signature.initial (name, 0) in
        let ty = make_type signature (name, []) in
        let variable = make_variable ("nominal", ty) in
        Weak.set types 0 (Some ty); Weak.set variables 0 (Some variable);
        ignore (free_set (root variable)) in
      populate ();
      forget_and_collect ();
      check "a forgotten dead term pins neither its free variable nor that variable's nominal type"
        (not (Weak.check types 0) && not (Weak.check variables 0)));

  run "same-spelled nominal types keep separate free-variable identities" (fun () ->
      let first = empty_type Signature.initial ("Cache.Distinct", 0)
      and second = empty_type Signature.initial ("Cache.Distinct", 0) in
      let ty = make_type first ("Cache.Distinct", [])
      and ty' = make_type second ("Cache.Distinct", []) in
      let variable = make_variable ("x", ty) and other = make_variable ("x", ty') in
      let term = root variable and term' = root other in
      check "the nominal types are different despite the same spelling" (not (type_equal ty ty'));
      ignore (free_set term); ignore (free_set term'); forget_and_collect ();
      check "live sets do not substitute a foreign nominal variable"
        (List.equal term_equal (free_set term) [variable]
         && List.equal term_equal (free_set term') [other]
         && not (term_equal variable other)));
  finish ()
