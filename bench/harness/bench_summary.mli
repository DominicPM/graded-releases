(** Summaries of recorded benchmark runs.

    [bench_summary.exe --timeout S [--label TEXT] [--summary FILE] RECORDS.jsonl ...]
    merges the JSON-lines records of one or more runs (for example a run
    resumed after an interruption) and prints the {!Bench_report.summary}
    table; [--summary] also writes the summary as JSON. *)
