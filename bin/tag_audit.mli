(** Audit of notable-result tags: which declarations carry which tags, which
    tags the documentation metadata does not register or whose keys are
    misshapen, and, given a list of entries, which entries no declaration is tagged for. *)

type listing
(** The entries of a list that tags are compared with. *)

val read_list : string -> listing
(** [read_list path] reads a tab-separated list with one entry per line,
    without a header, and the columns catalogue entry key, MSC code, MSC area
    name, theorem name and, optionally, flags for where it is formalised
    elsewhere. Catalogue keys retain optional disambiguating suffixes, so
    [Q1067156] and [Q1067156X] are distinct entries. A row that is not of
    that form is refused with {!Graded.Refusal.Refused}, naming its line,
    and a file that cannot be read raises [Sys_error]. *)

val run : Graded_presentation.Library_documentation.t -> against:listing option -> (Graded.Theory_name.t * Graded.Theory_document.checked) list -> int
(** [run inputs ~against theories] uses the captured documentation registry
    and reports, on standard output, over the checked [theories]:

    - the number of declarations tagged in each registered set;
    - a line [File.grd:line: error: kind name: …], in
      {!Check_output.finding}'s form, for each tag whose set is not
      registered or whose key is not of its set's kind;
    - each tag written on more than one declaration (information only, since
      a theorem and its helper lemmas may share a key).

    With [against], a list {!read_list} read, it also reports each key
    tagged under a Wikidata or catalogue set that the list lacks (probably a
    typo), in the same form, the entries no declaration is tagged for, grouped by MSC area
    with counts, and a line [N of M entries tagged].

    The status is 1 when a tag is of an unregistered set, has a misshapen key,
    or has a key absent from the list, and 0 otherwise: entries left untagged
    are no failure. The selected metadata/configuration must still match
    the snapshot taken before theory checking. *)
