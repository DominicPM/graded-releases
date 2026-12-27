(** Checking cost against library size: [synthetic.exe [THEORIES [IMPORTS
    [DECLARATIONS [JOBS [SEED [SAMPLES]]]]]]] checks an in-memory library shaped like
    the real one, cold and then with its imports installed from images, and
    reports wall time, live heap, footprint and per-theory seconds by
    ancestry size, running as [graded_cli check] runs;
    a positive [SAMPLES] also reports the largest live heap of that many
    samples during each load. [SYNTHETIC_GRAPH=dense] generates the denser
    graph of the first series of measurements instead,
    [SYNTHETIC_GRAPH=umbrella] gives each subject an umbrella that imports
    its theories publicly, which theories import in place of other
    subjects' theories, and
    [SYNTHETIC_PACK=1] packs the images between the loads, so that the
    second reads its imports from the pack. Each load reports the
    instructions it retired, where the host counts them.
    [SYNTHETIC_WRITE=DIRECTORY] writes the library, of any graph, as a theory root there,
    for [graded_cli check Synthetic.Top], and checks nothing.
    Timings are observations, not test gates. *)
