[@@@warning "+4"]

(** Bundles are checked where they are declared, theory-level or proof-local,
    by the same elaboration. *)

let define ?(local = false) ?fixed ?(resolve = fun _ -> None) ?on_occurrences ~control ~range theory name declarations =
  let fixed = match fixed with Some variables -> variables
    | None -> Option.fold ~none:[] ~some:(fun (_, locale) -> Locale.parameters locale) (Theory.target theory) in
  let rec prepare preview commands = function
    | [] -> Ok (List.rev commands)
    | range :: rest ->
        Search_control.step control;
        let cancelled () = Search_control.poll control; false in
        let registered name = if Option.is_some (resolve name) then None else Theory.registered_fact preview name in
        match Parser.parse_command_range ?on_occurrences ~registered ~cancelled (Theory.syntax preview)
            ~scope:(Theory.scope preview) ~fixed range with
        | Error diagnostic -> Error diagnostic
        | Ok command ->
            (* A notation is placed at its own declaration, not the bundle's. *)
            let command = match command with
              | Command.Notation notation -> Command.Notation (Mixfix.locate range notation)
              | Reflection _ | Native_mapping _ | Include _ | Attributes _ | Type _ | Derivation _ | Registration _ | Deriving _
              | Codata _ | Codata_view _ | Corec _ | Class _ | Subtype _ | Quotient _ | Specification _ | Instance _
              | Definition _ | Function _ | Match_function _ | Mutual_function _ | Partial_function _ | Type_alias _
              | Pattern _ | Relation _ | Import _ | Open _ | Hide_pattern _ | Hide _ | Namespace _ | Include_scope _
              | Rule_set _ | End | Defaulted _ -> command in
            let result = Diagnostic.protect ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration range (fun () ->
                match command with
                | Command.Attributes {name; attributes} ->
                    let theorems = match resolve name with Some ths -> ths | None -> Theory.registration_theorems preview name in
                    let attributes = Theory.resolve_attributes preview attributes in
                    fst (Theory.run preview (fun environment -> Environment.register environment attributes theorems))
                | Command.Include names -> Theory.include_bundles ~local:true preview names
                | Command.Notation _ -> fst (Theory.apply ~bundled:true preview command)
                | Reflection _ | Native_mapping _ | Type _ | Derivation _ | Registration _ | Deriving _ | Codata _ | Codata_view _
                | Corec _ | Class _ | Subtype _ | Quotient _ | Specification _ | Instance _ | Definition _ | Function _
                | Match_function _ | Mutual_function _ | Partial_function _ | Type_alias _ | Pattern _ | Relation _
                | Import _ | Open _ | Hide_pattern _ | Hide _ | Namespace _ | Include_scope _ | Rule_set _ | End | Defaulted _ ->
                    Refusal.refuse "a bundle may only contain fact registrations, notation and included bundles") in
            match result with Error diagnostic -> Error diagnostic | Ok preview -> prepare preview (command :: commands) rest in
  match declarations with
  | [] -> Error (Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration range "a bundle must contain at least one declaration")
  | _ :: _ ->
      match prepare theory [] declarations with
      | Error diagnostic -> Error diagnostic
      | Ok commands -> Diagnostic.protect ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration range
          (fun () -> Theory.define_bundle ~origin:range ~local ~resolve theory name commands)
