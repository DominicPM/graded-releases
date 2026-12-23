(** Pattern abbreviations bind exactly their parameters, belong to their
    signature, and join without choosing between different patterns. *)
open Graded
open Check

let signature = Theory.signature (Theory.import ~name:(Theory_name.of_string "Aliases") (Foundation.create (Bootstrap.create ())) [])

let range = Source.range (Source.make ~uri:"memory:///alias" ~version:0 "x") 0 1

let entry ?(parameters = ["x", Kernel.alpha_type]) ?(pattern = Match_spec.Variable ("x", Kernel.alpha_type)) name =
  {Pattern_alias.name = Ident.of_string name; parameters; pattern; range}

let () =
  run "an abbreviation is added, found and listed by name" (fun () ->
      let table = Pattern_alias.add signature (entry "Aliases.first") Pattern_alias.empty in
      check "it is a member" (Pattern_alias.mem "Aliases.first" table && not (Pattern_alias.mem "Aliases.second" table));
      check "it is found" (Option.map (fun (found : Pattern_alias.entry) -> Ident.to_string found.name)
                             (Pattern_alias.find "Aliases.first" table) = Some "Aliases.first");
      check_eq "it is listed" ~show:Fun.id "Aliases.first" (String.concat "," (List.map fst (Pattern_alias.bindings table)));
      check "adding the same entry again changes nothing"
        (Pattern_alias.bindings (Pattern_alias.add signature (entry "Aliases.first") table) = Pattern_alias.bindings table));
  run "an abbreviation must bind each declared parameter exactly" (fun () ->
      refused_with "a parameter it does not bind" "a pattern alias must bind each declared parameter exactly once and no other names"
        (fun () -> Pattern_alias.add signature (entry ~parameters:["x", Kernel.alpha_type; "y", Kernel.alpha_type] "Aliases.extra") Pattern_alias.empty);
      refused_with "a binding it does not declare" "a pattern alias must bind each declared parameter exactly once and no other names"
        (fun () -> Pattern_alias.add signature (entry ~parameters:[] "Aliases.undeclared") Pattern_alias.empty);
      refused_with "a parameter of another type" "a pattern alias must bind each declared parameter exactly once and no other names"
        (fun () -> Pattern_alias.add signature (entry ~parameters:["x", Kernel.prop_type] "Aliases.mistyped") Pattern_alias.empty));
  run "a different abbreviation of the same name conflicts" (fun () ->
      let table = Pattern_alias.add signature (entry "Aliases.same") Pattern_alias.empty in
      let other = entry ~parameters:["y", Kernel.alpha_type] ~pattern:(Match_spec.Variable ("y", Kernel.alpha_type)) "Aliases.same" in
      refused_with "adding it" "conflicting pattern alias Aliases.same" (fun () -> Pattern_alias.add signature other table);
      let elsewhere = Pattern_alias.add signature other Pattern_alias.empty in
      check "joining the same table twice is the table" (Pattern_alias.bindings (Pattern_alias.merge [table; table]) = Pattern_alias.bindings table);
      check "joining different abbreviations of one name conflicts"
        (match Pattern_alias.merge [table; elsewhere] with
         | _ -> false
         | exception Context_merge.Conflict _ -> true));
  run "difference removes names and origins can be relocated" (fun () ->
      let table = Pattern_alias.add signature (entry "Aliases.second") (Pattern_alias.add signature (entry "Aliases.first") Pattern_alias.empty) in
      let left = Pattern_alias.difference table (Pattern_alias.add signature (entry "Aliases.first") Pattern_alias.empty) in
      check_eq "what is left" ~show:Fun.id "Aliases.second" (String.concat "," (List.map fst (Pattern_alias.bindings left)));
      let source = Source.make ~uri:"memory:///moved" ~version:0 "xyz" in
      let moved = Pattern_alias.map_origins (fun _ -> Source.range source 1 2) table in
      check "every entry moves"
        (List.for_all (fun (_, (moved : Pattern_alias.entry)) -> moved.range = Source.range source 1 2) (Pattern_alias.bindings moved)));
  finish ()
