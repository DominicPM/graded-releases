[@@@warning "+4"]

type version = { major : int; minor : int; patch : int; qualifier : string }

let version text =
  let number text =
    if String.equal text "" || not (String.for_all (function '0' .. '9' -> true | _ -> false) text)
    then invalid_arg ("invalid compiler version " ^ text);
    match int_of_string_opt text with Some n -> n | None -> invalid_arg "compiler version component is too large" in
  (* A release number may be followed by a pre-release ([~alpha1],
     [-nightly]) or build ([+flambda]) qualifier, kept as written. *)
  let numbers, qualifier =
    match Seq.find (fun index -> String.contains "+~-" text.[index]) (Seq.init (String.length text) Fun.id) with
    | None -> text, ""
    | Some at when at + 1 = String.length text -> invalid_arg ("empty compiler version qualifier in " ^ text)
    | Some at -> String.sub text 0 at, String.sub text at (String.length text - at) in
  match String.split_on_char '.' numbers with
  | [major; minor] -> {major = number major; minor = number minor; patch = 0; qualifier}
  | [major; minor; patch] -> {major = number major; minor = number minor; patch = number patch; qualifier}
  | _ -> invalid_arg ("expected major.minor[.patch][+build|~pre|-pre], not " ^ text)

let prerelease v = String.starts_with ~prefix:"~" v.qualifier || String.starts_with ~prefix:"-" v.qualifier

let compare_version a b =
  match Int.compare a.major b.major with
  | 0 -> (match Int.compare a.minor b.minor with
      | 0 -> (match Int.compare a.patch b.patch with
          (* A pre-release comes before its release. *)
          | 0 -> Bool.compare (not (prerelease a)) (not (prerelease b))
          | n -> n)
      | n -> n)
  | n -> n
let version_string v = Printf.sprintf "%d.%d.%d%s" v.major v.minor v.patch v.qualifier

type t = {
  id : string; backend : string; semantic_model : string option; edition : string option;
  minimum : version; tested : version list; capabilities : string list;
}

let make ~id ~backend ~semantic_model ~edition ~minimum ~tested ~capabilities =
  if String.equal id "" || String.equal backend "" then invalid_arg "a compatibility profile needs an identity and backend";
  if Option.fold ~none:false ~some:(String.equal "") semantic_model || Option.fold ~none:false ~some:(String.equal "") edition then
    invalid_arg "empty semantic model or edition";
  let minimum = version minimum and tested = List.map version tested in
  if List.exists (fun v -> compare_version v minimum < 0) tested then invalid_arg "tested compiler below minimum";
  {id; backend; semantic_model; edition; minimum; tested;
   capabilities = List.sort_uniq String.compare capabilities}

let require profile requested =
  match List.filter (fun capability -> not (List.mem capability profile.capabilities)) requested |> List.sort_uniq String.compare with
  | [] -> Ok () | missing -> Error missing

let compiler profile actual =
  if compare_version actual profile.minimum < 0 then
    Error (Printf.sprintf "%s requires compiler >= %s; found %s" profile.id (version_string profile.minimum) (version_string actual))
  else Ok (List.exists (fun tested -> compare_version actual tested = 0 && String.equal actual.qualifier tested.qualifier) profile.tested)

let ocaml = make ~id:"ocaml-5.5-v1" ~backend:"ocaml" ~semantic_model:None ~edition:None
    ~minimum:"5.5.1" ~tested:[] ~capabilities:["algebraic-data"; "polymorphism"; "closures"; "modules"; "odoc"]
let rust = make ~id:"rust-2024-v1" ~backend:"rust" ~semantic_model:None ~edition:(Some "2024")
    ~minimum:"1.92.0" ~tested:[] ~capabilities:["algebraic-data"; "generics"; "ownership"; "modules"; "rustdoc"]
