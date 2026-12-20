[@@@warning "+4"]

(** These registrations change automation, never the logical signature. *)
type t = Simp | Cong | Intro | Elim | Dest | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec
  | Set of Ident.t

let spellings = [
  Simp, "simp"; Cong, "cong"; Intro, "intro"; Elim, "elim"; Dest, "dest"; Split, "split"; Trans, "trans"; Sym, "sym";
  Algebra, "algebra"; Code, "code"; Recursion, "recursion"; Sep, "sep"; Wp, "wp"; Spec, "spec";
]

let builtin = List.map snd spellings

let to_string = function
  | Set name -> Ident.to_string name
  | (Simp | Cong | Intro | Elim | Dest | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec) as attribute ->
      List.assoc attribute spellings

let of_string name =
  match List.find_opt (fun (_, spelling) -> spelling = name) spellings with
  | Some (attribute, _) -> attribute
  | None -> Refusal.refuse ("unknown theorem attribute " ^ name)

let of_name name =
  match Ident.components name with
  | [ word ] when List.mem word builtin -> of_string word
  | _ -> Set name
