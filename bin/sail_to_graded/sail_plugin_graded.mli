(** The [graded] target of Sail, loaded as a plugin.

    Running [sail --plugin sail_plugin_graded.cmxs --graded] over a Sail
    model writes Graded theories and the table of Sail and Graded names to
    the directory given by [--graded-output_dir]. The plugin has no
    interface of its own: loading it registers the target. *)
