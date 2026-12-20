open Graded
open Check

let () =
  run "internal construction namespaces include nested members" (fun () ->
      List.iter (fun name -> check (name ^ " is internal") (Generated_name.is_internal name))
        ["Theory.declaration.internal.tree"; "Theory.declaration.internal.tree.case";
         "declaration.internal.deep.member"];
      List.iter (fun name -> check (name ^ " is public") (not (Generated_name.is_internal name)))
        ["internal"; "internal.member"; "Theory.declaration.internal";
         "Theory.declaration.internalized.member"; "Theory.declaration.case"]);
  finish ()
