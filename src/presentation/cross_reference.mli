(** Which declarations use which: for each command a theory page shows, the
    shown commands whose statements, definitions or proofs name something it
    declared, as checking resolved their occurrences.

    A declaration's users are known only once every theory is checked, while
    its page is written as soon as its own theory is: the page carries
    markers where its users go, and {!inserts} gives what fills them once
    every theory is. *)

type t

val create : unit -> t
(** No use yet. *)

val add : t -> Entity_index.t -> Graded.Theory_name.t -> Graded.Theory_document.Presentation.t -> unit
(** Record the uses made by a theory's shown commands, once what they use is
    indexed. A command's use of what it declares itself is not counted.
    Safe to call from several domains. *)

val used_by : t -> Graded.Theory_name.t -> int -> (Graded.Theory_name.t * Graded.Documentation.entity) list
(** The users of the command at this zero-based position in this theory: each
    using command's theory and the first declaration it made, by theory name
    and then position. *)

val inline_limit : int
(** How many users a declaration's page lists before the rest are left to its
    theory's asset of further users. *)

val asset : Graded.Theory_name.t -> string
(** The site path of the asset holding the further users of a theory's
    declarations. *)

val toggle : int -> Html.t
(** The marker ({!Documentation_snapshot.Inserts.marker}) a theory page
    puts among the actions of the declaration its command at this position
    names, where the toggle that shows its users goes. *)

val listing : int -> Html.t
(** The marker a theory page puts where the users of the declaration its
    command at this position names are listed. *)

val inserts : t -> Entity_index.t -> Graded.Theory_name.t -> (int * Html.t) list
(** What fills a theory page's markers, by insert index, for each
    declaration somebody uses: a toggle "Used by N", and a list of the first
    {!inline_limit} users, each linked, with its theory where that is
    another, and a button for the rest. A marker of a declaration nobody
    uses has no insert. *)

val assets : Entity_index.t -> t -> (string * string) list
(** The files of each theory's asset of further users
    ({!Site_content.script_asset}), by site path: a script adding to
    [window.gradedUses], under each declaration with more users than
    {!inline_limit}, the users beyond those its page lists, each as its link,
    its name and, unless it is in the same theory, its theory. *)
