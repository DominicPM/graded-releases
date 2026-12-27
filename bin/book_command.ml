(** Standalone documentation-book command; see the interface. *)
let synopsis = "graded_cli book --root DIRECTORY --output DIRECTORY [--publication-output DIRECTORY] [--asset-root DIRECTORY] \
                [--repository-root DIRECTORY --repository-url URL [--repository-directory-url URL] [--repository-anchor-style graded|github]]"

let run () =
  let output = ref None and publication_output = ref None and asset_root = ref None and repository_root = ref None
  and repository_url = ref None and directory_url = ref None and anchor_style = ref None in
  let extra = [
    "--output", Arg.String (fun value -> output := Some value), "DIRECTORY Write the book into DIRECTORY";
    "--publication-output", Arg.String (fun value -> publication_output := Some value), "DIRECTORY Validate the final path when rendering to a typesetting stage";
    "--asset-root", Arg.String (fun value -> asset_root := Some value), "DIRECTORY Resolve interactive figure assets beneath DIRECTORY";
    "--repository-anchor-style", Arg.Symbol (["graded"; "github"], (fun value -> anchor_style := Some value)), "STYLE Heading-fragment convention of the repository web host";
    "--repository-root", Arg.String (fun value -> repository_root := Some value), "DIRECTORY Confine linked repository sources beneath DIRECTORY";
    "--repository-url", Arg.String (fun value -> repository_url := Some value), "URL Web base for linked repository files";
    "--repository-directory-url", Arg.String (fun value -> directory_url := Some value), "URL Web base for linked repository directories (defaults to --repository-url)"] in
  let options, arguments = Runtime_options.parse ~common:["--root"; "--memory-limit"] ~usage:synopsis ~extra () in
  if arguments <> ["book"] then raise (Runtime_options.Usage "book takes its chapters from --root/book.json");
  let output = match !output with Some output -> output | None -> raise (Runtime_options.Usage "book requires --output DIRECTORY") in
  let repository = match !repository_root, !repository_url, !directory_url with
    | None, None, None -> None
    | Some root, Some files, directories -> Some {Graded_presentation.Book_site.root; files; directories = Option.value ~default:files directories;
        anchors = (match !anchor_style with Some "github" -> Github | Some _ -> Graded
                   | None -> if String.starts_with ~prefix:"https://github.com/" files then Github else Graded)}
    | _ -> raise (Runtime_options.Usage "repository links require both --repository-root and --repository-url") in
  let draw = Graded_presentation.Tikz.drawer () in
  let started = Deadline.start () in
  let report = try Graded_presentation.Book_site.write ~draw
      ~asset_root:(Option.value ~default:options.root !asset_root) ?repository ?publication_output:!publication_output ~root:options.root ~output ()
    with
    | Graded_presentation.Figure_assets.Rejected diagnostic -> Graded_presentation.Publication_error.fail (Graded.Diagnostic.to_string diagnostic) in
  Option.iter (fun cache -> Graded_presentation.Tikz.forget_unused ~cache) (Graded_presentation.Tikz.default_cache ());
  Printf.eprintf "rendered %d book page%s and %d TikZ pictures in %.1f s; wrote %s\n%!"
    report.pages (if report.pages = 1 then "" else "s") report.pictures (Deadline.elapsed started) output;
  0
