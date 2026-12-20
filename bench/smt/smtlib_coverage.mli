(** Coverage of the generated Graded SMT-LIB front end: each script is read
    and elaborated by [Logic.SMT.SMTLIB.Elaboration.Script.elaborate_script]
    without solving, in a forked worker under a deadline, and one JSON line
    per script gives its logic, family, size, outcome and time. An
    elaborated script reports its number of queries and the most facts any
    query cites; a refused one reports the elaboration error's constructor,
    its byte offset when it has one, and the front end's own error text with
    line and column ([Logic.SMT.SMTLIB.Responses.elaboration_error_text]).

    Usage: [smtlib_coverage.exe [--seconds S] [--jobs N] [--output FILE] ROOT ...],
    where each [ROOT] is a directory searched recursively for [.smt2] files,
    such as a sample laid out as [ROOT/LOGIC/FAMILY/FILE]. The scripts are
    untrusted data and are only read. *)
