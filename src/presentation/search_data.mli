(** The data the site's search reads, written by the site and searched
    in the reader's browser by its script.

    A page loads the index when its search box is focused, and searches
    names and tags in it at once. Statements and documentation are searched
    by their terms, the tokens {!tokens} gives, in shards a query loads only
    as it needs them: the shard of terms holding each typed word's start,
    then the shards of text of the entries whose statement or prose must be
    read, to find a word whose tokens must follow one another, or to show
    the results' snippets. *)

val entries : Entity_card.t -> Graded.Theory_name.t -> Graded.Theory_document.Presentation.t ->
  Documentation_snapshot.search_entry list * (string * string) list
(** The canonical semantic rows of one theory, made in its job with its own
    cards: the theory's row, then those of the declarations it owns in
    entity order, each with its texts as {!Documentation_snapshot.search}
    stores them. A site's rows are its theories' in theory-name order. Every
    field is plain data and retains no theory or checked command state. *)

val files : bodies:string -> (unit -> Documentation_snapshot.search Seq.t) ->
  (string -> string -> unit) -> string list
(** Emit the search's scripts from frozen rows, each theory's as the
    sequence gives them, whose texts are in the store at [bodies], one
    complete file at a time. Return their paths in index, entries,
    term-shard and text-shard order. The sequence is read afresh for each of three passes,
    as {!Documentation_snapshot.Reader.searches} reads it from a snapshot.
    The callback must not retain its contents. In the text pass, each
    theory's texts are read once while postings are spooled and completed
    text shards are emitted. Term shards are emitted afterwards, one at a
    time. Temporary postings live beside the store.
    Raise {!Publication_error.Failed} as {!Documentation_snapshot.search_texts} does.

    [assets/search-index.js] defines [window.gradedSearch], an object of
    [words], the kinds and keywords of entries, [theories], the theories
    whose pages entries link, [terms], the key of every shard of terms, and
    [text], the number of entries in a shard of text.
    [assets/search/entries.js] sets [window.gradedSearchEntries], a row for
    each declaration and theory; a library with many entries writes it in
    parts as {!Site_content.script_asset} does, which loading the asset loads
    together. A row has the positions of its
    kind and of the keyword that declared it in [words], the position of
    its theory, its name within that theory (empty for the theory itself,
    or its whole name, alone in an array, when it is not within the
    theory), the tags of its documentation as strings such as
    ["1000theorems:Q1188392"], for a fact proved at any grade but [I] the
    names of its grades, and last the fragment of its link on the theory's
    page, only when that is not the fragment of its kind and name; empty
    trailing fields are left out. The script also defines
    [window.gradedGrades], from {!Grades.search_table}.

    A shard of terms, [assets/search/terms/HEX.js] for the hexadecimal
    UTF-8 of its key, sets [window.gradedSearchTerms[KEY]]: for each term
    whose first two characters, or only one, are the key, the entries whose
    statement and whose prose have it, and, under the empty term of a
    one-character key, the entries with a word in either beginning with
    that character. Entries are given in increasing order, each by its
    distance from the one before, the first from -1, and [-n] stands for
    the [n] entries that follow the one before.

    A shard of text, [assets/search/text/N.js], sets
    [window.gradedSearchText[N]]: for the [N]th run of entries, in the
    index's order, the statement or type as plain text (for a fact or
    constant), without its grades, and the full documentation text. Theory
    entries include their introductions and section prose. Complete text is
    indexed; the browser cuts only the visible result snippets. *)

val tokens : string -> string list
(** The tokens of a text as the site's search reads it: its lower case,
    as JavaScript's [toLowerCase] gives it, cut into runs of letters,
    numbers, underscores and primes and single other characters, white space
    separating them. *)
