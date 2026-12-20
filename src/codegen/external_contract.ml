[@@@warning "+4"]

type t = {label : string; statement : string; source : Graded.Source.range option}
let path names = not (List.is_empty names) && List.length names <= 64 && List.for_all (fun name ->
    String.length name <= 200 && name <> "" &&
    (match name.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false)
    && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) name) names
let problems contract paths =
  let problem text = Problem.make ?primary:contract.source Problem.Mapping text in
  (if String.length contract.label > 1024 || String.length contract.statement > 65_536 || String.trim contract.label = "" || String.trim contract.statement = "" then
     [problem "external mappings need a nonempty label of at most 1 KiB and contract of at most 64 KiB"] else [])
  @ (if List.for_all path paths then [] else [problem "native paths must contain bounded identifier components, not source text"])
