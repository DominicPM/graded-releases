(** The build-time generator of the site's embedded assets. Given files on the
    command line, it prints an OCaml module whose [files] binds each path, as
    it was named, to that file's bytes. It exports nothing. *)
