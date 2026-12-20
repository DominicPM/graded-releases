(** The command-line checker: [check] checks a theory and everything it
    imports, [style] checks source layout and documentation, [html] renders a theory closure as a static site, and [audit]
    reports unneeded premises, class contexts and imports.  It exits 0 on
    success, 1 when a check fails and 2 on a usage error. *)
