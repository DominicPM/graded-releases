(** Compare every profiled solver with a fresh command-line export. *)
open Check

let () =
  let profiles = Sys.readdir "../src/automation/solvers/profiles" |> Array.to_list in
  let roles = List.filter_map (fun file ->
      if Filename.check_suffix file ".toml" then Some (Filename.chop_suffix file ".toml") else None)
      profiles |> List.sort String.compare in
  let selected = match List.tl (Array.to_list Sys.argv) with [] -> roles | names -> names in
  check "there are solver profiles to compare" (roles <> []);
  List.iter (fun role ->
      run ("regenerate " ^ role) (fun () ->
          if not (List.mem role roles) then failwith ("unknown solver profile " ^ role);
          Solver_profile.check role)) selected;
  finish ()
