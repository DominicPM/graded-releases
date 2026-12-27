let version = Release_identifier.version

let development_suffix = "-dev"

let development version =
  if String.ends_with ~suffix:development_suffix version then
    Some (String.sub version 0 (String.length version - String.length development_suffix))
  else None
