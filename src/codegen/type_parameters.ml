[@@@warning "+4"]

module Names = Set.Make (String)
let names ?control ty =
  let control = Graded.Search_control.resolve control in
  let rec visit seen found = function
    | [] -> List.rev found
    | ty :: pending ->
        Graded.Search_control.step control;
        match ty with
        | Graded.Kernel.Type_variable name ->
            if Names.mem name seen then visit seen found pending
            else visit (Names.add name seen) (name :: found) pending
        | Type_application (_, arguments, _) ->
            visit seen found (List.rev_append (List.rev arguments) pending) in
  visit Names.empty [] [ty]
