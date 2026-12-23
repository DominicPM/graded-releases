(** What a loaded closure keeps grows with its theories, not with the
    pairs of them: a theory keeps what it declares and what its imports
    make visible, shared with the theories it imported, never a copy of its
    ancestry. Sizes are words reachable from the loader, which depend only
    on what was checked, not on time or on the collector. *)
open Graded
open Check

let base = Foundation.create (Bootstrap.create ())

let name index = Printf.sprintf "T%03d" index

(* A theory declaring a constant, a rewrite and a notation of its own, so
   that each adds to every kind of table an importer joins. *)
let body index = Printf.sprintf
    "def c%d : prop → prop where c%d p = p\n\
     lemma c%d_simp [simp]: shows c%d p = p by (simp add: c%d.def)\n\
     notation word%d : \"w%d\" at 1001 = c%d\n" index index index index index index index index

(* A theory declaring a locale with a definition, a registered fact and a
   notation, a second one with a sublocale of the first, an interpretation of
   it, and a class with an instance. Everything a locale declares is kept
   again at each of its instances, and an importer joins them all. *)
let structured index = Printf.sprintf
    "locale Base%d = fixes p : prop where\n\
     \  def held : prop where held = p\n\
     \  lemma held_simp [simp]: shows held = p by (simp add: held.def)\n\
     end\n\
     locale Above%d = fixes p : prop where\n\
     \  sublocale Low: Base%d (p ∧ p) by truth\n\
     \  lemma low: shows Low.held ⇒ Low.held by (intro; assumption)\n\
     end\n\
     interpretation At%d: Above%d (⊤) by truth\n\
     class marked%d α where\n\
     \  mark%d : α → prop\n\
     instance marked%d prop where\n\
     \  def mark%d : prop → prop where mark%d p = p\n\
     by truth\n" index index index index index index index index index index

(* Theory [index], importing the theories [imports] names. *)
let source body imports index =
  let imports = String.concat "" (List.map (fun imported -> Printf.sprintf "import %s\n" (name imported)) (imports index)) in
  Printf.sprintf "theory %s where\n%s%s" (name index) imports (body index)

(* The words the loader holds once the closure of [count] theories is
   loaded, the last importing the rest along [imports]. *)
let footprint body imports count =
  let read theory =
    let text = Theory_name.to_string theory in
    match int_of_string_opt (String.sub text 1 (String.length text - 1)) with
    | Some index when String.length text = 4 && text.[0] = 'T' && index < count ->
        Ok (Source.make ~uri:("file:///" ^ text ^ ".grd") ~version:1 (source body imports index))
    | Some _ | None -> Error "missing" in
  let loader, _ = Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (Theory_name.of_string (name (count - 1)))
                  |> success in
  Obj.reachable_words (Obj.repr loader)

(* What 62 theories hold beyond the first, against what 14 do: a closure
   with 4.4 times as many theories may hold a quarter more than 4.4 times as
   much, as its tables are deeper, but no more. One that copied what each
   theory reaches of its ancestry would hold some 18 times as much. *)
let near_linear label body imports =
  let empty = footprint body imports 1 in
  let small = footprint body imports 15 - empty and large = footprint body imports 63 - empty in
  measure "%s: %d against %d words" label large small;
  check (Printf.sprintf "%s: 62 theories hold %d words beyond the first, 14 hold %d" label large small)
    (float_of_int large <= 1.25 *. 62. /. 14. *. float_of_int small)

let () =
  let chain index = if index = 0 then [] else [index - 1] in
  (* Layers of two, each importing both of the layer before. *)
  let diamonds index = if index < 2 then [] else let layer = index / 2 in [2 * layer - 2; 2 * layer - 1] in
  run "a closure's footprint grows linearly with its theories" (fun () ->
      near_linear "a chain" body chain;
      near_linear "a lattice of diamonds" body diamonds);
  run "so does that of a closure whose theories declare locales, instances and classes" (fun () ->
      near_linear "a chain" structured chain;
      near_linear "a lattice of diamonds" structured diamonds);
  finish ()
