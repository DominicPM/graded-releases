(** Which theories' proofs used which methods, as a store of theory images
    records it ({!Graded.Theory_image.proof_usages}).

    [graded_cli users NAME...] lists the theories whose proofs called any
    of the methods named or entered any of the engines named: a built-in
    method by its name, such as [simp] or [omega], a method macro or
    extension by its qualified name, and an engine by its
    {!Graded.Mechanism_usage.engine_name}, such as [simplifier]. Longest
    proofs first, each with the seconds its proofs took, its latest check's
    duration where the store records one, and the names it used. Without a
    name it lists every method and engine recorded, with how many theories
    used it and their proofs' seconds. [--root] restricts either
    list to the theories with a source beneath that root, and locates the
    default store as other commands do; [--artefact-cache] names the store
    instead. It reads only the images' records, loading no theory, so that a
    regression run can choose the theories a change to a method or an engine
    may affect. *)

val synopsis : string
(** Usage for [graded_cli users]. *)

val run : unit -> int
(** Print the list, as text or with [--format json] as one JSON document.
    Return zero, whether or not any theory matched. *)
