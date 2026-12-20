(** Scaling of [sat] on Boolean circuits written with [let].

    [circuit_bench.exe [OPTIONS] LIBRARY_ROOT]

    For each size, a theory importing [Data.Boolean.Basic],
    [Data.Boolean.Bitwise], [Function.Basic] and
    [Logic.Propositional.Circuit.Adder] from [LIBRARY_ROOT] states one
    circuit lemma and proves it by [sat], checked in its own process.
    Families:
    - [chain]: [a₁ = (x && y) || z], [aₖ₊₁ = aₖ && notb (aₖ && x)], goal
      [lift (notb (aₙ && x))], every signal used twice;
    - [ladder]: [aₖ₊₁ = if aₖ then bₖ else cₖ], [bₖ₊₁ = aₖ || bₖ],
      [cₖ₊₁ = aₖ && cₖ] from [a₀ = x], [b₀ = y], [c₀ = z], goal
      [lift (if aₙ then aₙ || bₙ || cₙ else notb aₙ)], three-way fan-out with
      multiplexers;
    - [carry]: the carry chain of an [n]-bit adder in two forms,
      [cₖ₊₁ = (aₖ && bₖ) || (cₖ && (aₖ XOR bₖ))] and the majority
      [dₖ₊₁ = (aₖ && bₖ) || (aₖ && dₖ) || (bₖ && dₖ)] from [d₀ = c₀], goal
      [lift (if cₙ then dₙ else notb dₙ)], an equivalence that needs search
      ([sat (fuel 1000000) (work 50000000)]);
    - [adder] (one size): [lookahead_add x y c] agrees with
      [ripple_add x y c] on every sum line and the carry-out, with both sums
      bound as records by [let].

    Each record gives the family, the size, whether the lemma checked, the
    wall time, the search steps the theory used and any diagnostic.

    Options: [--family F] (repeatable; default all four), [--sizes N,N,...]
    (default 2,6,12,14,20,30,60,100), [--timeout S] (harness wall limit per
    lemma, default 300), [--output FILE] (JSON lines, default standard
    output). A table is printed on standard error. *)
