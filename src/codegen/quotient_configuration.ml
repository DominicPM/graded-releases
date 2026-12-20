[@@@warning "+4"]

open Graded

let assemble ?control ?(world = World.intuitionistic) ?implementations ?(contexts = []) theory ~mappings (target : Profile.target) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let resolve (specification : Profile.quotient_operation) =
    let fail message = Error [Problem.make ~primary:specification.source Problem.QuotientConfiguration message] in
    Result.bind (Constant_selector.resolve ~control ~source_code:Problem.QuotientConfiguration
        ~instance_code:Problem.QuotientConfiguration ~source:specification.source theory specification.source_name) (fun selector ->
      let parsed = try Ok (Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) specification.quotient_type)
        with Kernel.Refused message | Refusal.Refused message -> fail message in
      Result.bind parsed (fun ty -> match Source_quotient.find theory ty with
        | None -> fail "the selected type has no checked quotient declaration"
        | Some quotient ->
            let operation = Constant_selector.constant selector in
            match specification.law with
            | None when Kernel.term_equal operation quotient.projection ->
                Source_quotient_operation.projection ~world theory ~quotient
            | None -> fail "a quotient operation other than the quotient's projection names its representative law"
            | Some law ->
                let fact = match Theory.resolve_fact theory (Ident.of_string law) with
                  | Some fact -> Ok fact
                  | None -> fail (Theory.unknown_fact theory (Ident.of_string law)) in
                Result.bind fact (fun fact -> match fact.theorems with
                  | [law] -> Source_quotient_operation.create ~world theory ~quotient ~operation ~law
                  | _ -> fail "a quotient operation law must name exactly one theorem"))) in
  let rec collect receipts = function
    | [] -> Ok (List.rev receipts)
    | specification :: rest ->
        Search_control.step control;
        Result.bind (resolve specification) (fun receipt -> collect (receipt :: receipts) rest) in
  Result.bind (collect [] target.quotients) (fun receipts ->
    Result.map (fun operations -> operations, {target with quotients = []})
      (Functional_operation.with_quotients ~control ~world ?implementations ~contexts theory ~mappings receipts (Functional_operation.empty ())))
