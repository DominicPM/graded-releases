(** The command line of the AARCHMRS-to-Graded generator.

    [aarchmrs_to_graded --features-json FILE --feature-table FILE
    --output-directory DIR --theory-prefix PATH] reads Arm's Features.json
    and the feature table, and writes the features theory, the constraints
    theory and their umbrella (see {!Configuration_theories}) into [DIR] as
    [Features.grd], [Constraints.grd] and [LAST.grd], where [LAST] is the
    last component of [PATH]. It prints how many constraints it translated
    and how many it left to the implementation. *)
