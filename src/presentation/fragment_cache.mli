(** What a theory's job writes of a site, kept between runs so that a
    theory whose pages could not differ is not written again: printing its
    signatures, the costliest step of writing a site, then runs only for
    the theories that changed and those importing them.

    A theory's {!fragment} is a function of the theory's source, where it
    was read from, the sources of the theories it imports, directly or not,
    the tag registry, and what in the program writing the site decides a
    page ({!create}); its {!key} digests
    all of them. Nothing else the fragment shows is read: what a site
    decides only once every theory is frozen, such as the uses of each
    declaration, every breadcrumb, the cards of declarations no theory owns
    and the front page, is written in each run. The extraction can also
    cache a root's fragment under a separate key that includes the shown
    theories and the rendered overview of the library.

    The cache is presentation output only, and grants no theorem authority.
    Its entries are published as they stand, so it is a private directory
    ({!User_cache.private_directory}). An entry is accepted only when it is
    a regular file of this user's, closed to others, whose header names its
    key and whose contents have the digest it ends with and decode
    completely; anything else is reported as damaged and written afresh.
    An entry is written as it is encoded and decoded as it is read, so a
    fragment is never held as bytes beside its pages. *)

type fragment = {
  pages : Page_content.t list;  (** The theory's page and its source page. *)
  cards : (string * string) list;  (** The files of the asset of its own cards: site path and contents. *)
  search : Documentation_snapshot.search_entry list;  (** Its search rows. *)
  texts : (string * string) list;  (** Each row's statement and prose. *)
  rows : ((string * string * int) * Tag_page.row) list;
  (** The entries of the tagged declarations it writes, by key, theory and line. *)
  contribution : Entity_card.contribution;  (** What its cards add to the site's. *)
}
(** Everything a theory's job writes that printing its signatures decides. *)

type t
(** A cache, which several domains may use at once. *)

val create : identity:string -> string -> (t, string) result
(** The cache in a directory, made private if it is absent, for the
    program [identity] names: a digest of everything that decides how the
    program writes a page, so that a program that might write a page
    differently never reads what another wrote, while a rebuild that
    changes none of it does. Why the directory cannot serve, if it
    cannot. *)

val key : t -> name:Graded.Theory_name.t -> source:Graded.Source.t -> registry:Tag_registry.t ->
  imports:(Graded.Theory_name.t * string) list -> string
(** The key of a theory's fragment: a digest of the cache's identity, the
    theory's name, its source's URI and text, the tag registry, and each
    theory it imports with that theory's own key, in any order. *)

val find : t -> theory:Graded.Theory_name.t -> string -> fragment option
(** The fragment stored under the key, if an intact one is. *)

val add : t -> theory:Graded.Theory_name.t -> string -> fragment -> unit
(** Store the fragment under the key, replacing any entry, written beside it
    and renamed into place so that no reader sees part of one. A fragment
    that cannot be written, for want of space say, is reported unwritten;
    it raises nothing. *)

type usage = {
  reused : string list;  (** Theories whose fragment was found, by name. *)
  written : string list;  (** Theories whose fragment was stored. *)
  damaged : string list;  (** Theories whose entry was refused and written afresh. *)
  unwritten : string list;  (** Theories whose fragment could not be stored. *)
}
(** What a cache did in this run, each list in name order. *)

val usage : t -> usage

val default_limit : int
(** 4 GiB. *)

val forget_unused : ?limit:int -> t -> unit
(** Remove the entries this run neither read nor wrote that were last used
    more than thirty days ago, then the least recently used of the rest
    until the cache holds at most [limit] bytes (default {!default_limit})
    or only what this run used, and any partial entry a run killed while
    writing left more than a day ago. Faults removing an entry are
    ignored. *)
