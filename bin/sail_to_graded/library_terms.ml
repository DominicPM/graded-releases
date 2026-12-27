(* The library terms that translations print, and the theories they use;
   see the interface. *)

module G = Graded

let used : (string, unit) Hashtbl.t = Hashtbl.create 64

(* The theories that the declaration being translated uses, apart from
   those that an earlier declaration used. *)
let used_here : (string, unit) Hashtbl.t = Hashtbl.create 64

let require theory = Hashtbl.replace used theory (); Hashtbl.replace used_here theory ()

let imports () = List.sort compare (Hashtbl.fold (fun theory () all -> theory :: all) used [])

let restart_imports () = Hashtbl.reset used_here

let imports_here () = List.sort compare (Hashtbl.fold (fun theory () all -> theory :: all) used_here [])

let reset_imports () = Hashtbl.reset used

(* The imports gathered so far, to restore when a declaration whose
   translation recorded more is left out. *)
let save_imports () =
  let saved = Hashtbl.copy used in
  fun () -> Hashtbl.reset used; Hashtbl.iter (Hashtbl.replace used) saved

(* The library declarations the translation emits, by their roles in the
   binding table, which names them and their owners. *)

let use role = List.iter require (Library.owners role)

(* An operator of the library: the binding table's notation for the role,
   which must be the operator the translator prints. *)
let operator role (op : G.operator) =
  use role;
  if Library.name role <> op.G.symbol then
    failwith (Printf.sprintf "the library binding table writes %s as %s, but the translator prints %s"
      role (Library.name role) op.G.symbol);
  op

let library role arguments = G.Apply (G.Library role, arguments)

let infix role op left right = G.Infix (operator role op, left, right)

let natural_literal n =
  use "natural numeral";
  G.Literal (Nat_big_num.to_string n)

(* Whether a name is a constructor: one of the model's or one of the
   library's that a generated theory uses. *)
let is_constructor name =
  Naming.is_constructor name || List.mem name (String.split_on_char ',' (Library.name "reserved constructors"))

let pure term = library "pure" [term]

let truth_role value = if value then "true" else "false"

let truth value = use (truth_role value); G.Name (Library.name (truth_role value))

let truth_value = function
  | G.Name name when name = Library.name "true" -> Some true
  | G.Name name when name = Library.name "false" -> Some false
  | _ -> None

let truth_pattern value = use (truth_role value); G.Literal_pattern (Library.name (truth_role value))

let negated term = library "notb" [term]

let both a b = infix "and" G.conjunction a b

let either a b = infix "or" G.disjunction a b

(* The zero word. *)
let word_zero () = use "word zero"; G.Literal (Library.name "word zero")

(* A word literal as Sail writes it, so that the literals compared with
   one word have one form ([0b00], [0b01]); a one-digit word is the word
   ring's [0] or [1]. *)
let bits_literal text =
  if text = "0" then word_zero ()
  else if text = "1" then (use "word one"; G.Literal (Library.name "word one"))
  else (use "word numeral"; G.Literal ("0b" ^ text))

(* The binary digits of a word literal, most significant first. *)
let literal_digits text =
  let n = String.length text in
  if n > 2 && String.sub text 0 2 = "0b" then Some (String.sub text 2 (n - 2))
  else if n > 2 && String.sub text 0 2 = "0x" then
    let nibble c =
      let v = int_of_string ("0x" ^ String.make 1 c) in
      String.init 4 (fun i -> if v land (1 lsl (3 - i)) <> 0 then '1' else '0') in
    Some (String.concat "" (List.map nibble (List.of_seq (String.to_seq (String.sub text 2 (n - 2))))))
  else None
