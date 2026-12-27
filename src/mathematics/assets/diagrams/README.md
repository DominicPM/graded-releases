# Interactive mathematical figures

A figure is a reviewed JavaScript factory and a matching static SVG. Its
reference in a documentation comment is a captioned fence:

````graded
/// ```interactive Describe the mathematical point of the figure
/// assets/diagrams/geometry/example.js
/// ```
````

Paths are relative to the root of the library that owns the theory, not the
theory's directory, so a theory of a library built on the mathematics library
keeps its figures beneath that library's root. A site spanning several
libraries publishes all their figures at their paths in one directory, so a
path that two libraries both hold must have identical contents; give a new
figure a path that no other library uses. Use ASCII letters, digits, hyphens and underscores in
path components; dots are allowed within names. Components must start with a
letter, digit, hyphen or underscore. Absolute paths, URLs, traversal, and
symlinks escaping the diagram directory are rejected. The `.svg` companion is
required. Both files are read before the publisher replaces an existing site;
JavaScript is never executed by the checker or publisher. Only referenced
pairs are copied.

The runtime bundles JSXGraph and Anime.js. Scripts load once using classic
script elements, so generated figures work from disk as well as HTTP. Keep
each factory self-contained. Include its data locally and avoid runtime
imports or network resources.

## Existing examples

| Factory | Mathematical role | Checked documentation |
| --- | --- | --- |
| [Nine-point circle](geometry/nine-point.js) | Dependent constructions, draggable vertices, and explicit collinearity handling | [NinePoint.grd](../../Geometry/Euclidean/NinePoint.grd) |
| [Matrix action](algebra/matrix-action.js) | Direct and sequential matrix action, reversed composition and a collapsing map | [Operations.grd](../../Algebra/Matrix/Operations.grd) |
| [Derivative](analysis/derivative.js) | A secant approaching a tangent, with its slope and approximation remainder | [Derivative.grd](../../Analysis/Derivative.grd) |
| [Wirtinger equality](analysis/wirtinger.js) | Harmonic coefficients, exact energy formulae, and the equality case | [WirtingerEquality.grd](../../Analysis/Fourier/WirtingerEquality.grd) |
| [Convergence](analysis/convergence.js) | Fixed probes, moving witnesses and uniform error bounds | [UniformConvergence.grd](../../Analysis/UniformConvergence.grd) |
| [Continuity](analysis/continuity.js) | An explicit epsilon–delta response controlling a whole neighbourhood | [Continuity.grd](../../Analysis/Continuity.grd) |
| [Fejér kernels](analysis/fejer.js) | Normalisation, positivity and quantitative tail concentration | [Fejer.grd](../../Analysis/Fourier/Fejer.grd) |
| [Variance and covariance](analysis/variance-covariance.js) | Signed covariance corrections and a dependent but uncorrelated finite family | [Expectation.grd](../../Analysis/Probability/Expectation.grd) |
| [Density integrals](analysis/density.js) | Reweighted masses, signed contributions and the zero-mass normalisation boundary | [Integral.grd](../../Analysis/Measure/Density/Integral.grd) |
| [Product mediator](category/product-mediator.js) | Exhaustive finite maps and the unique compatible mediator | [BinaryProduct.grd](../../Category/Instances/Sets/BinaryProduct.grd) |
| [Naturality](category/naturality.js) | All sixteen component families, commuting composites and pointwise invertibility | [Isomorphism.grd](../../Category/NaturalTransformation/Isomorphism.grd) |
| [Parallel reduction](../../../libraries/programming-languages/assets/diagrams/computation/parallel-reduction.js) | Duplicated redexes, two ordinary joining steps and a single parallel join | [Parallel.grd](../../../libraries/programming-languages/Language/Lambda/Parallel.grd) |
| [Parity automaton](computation/parity-automaton.js) | Prefix states and the invariant characterising acceptance | [Basic.grd](../../Computability/FormalLanguage/Automaton/Basic.grd) |
| [Tape contents](computation/tape-contents.js) | Different finite descriptors, equal exterior-blank contents and paired operations | [Equivalence.grd](../../Computability/Turing/Tape/Equivalence.grd) |
| [Branch allowances](../../../libraries/complexity/assets/diagrams/computation/branch-allowance.js) | Existential acceptance versus all-branch bounds, including a nonaccepting loop | [Nondeterministic time](../../../libraries/complexity/Complexity/Nondeterministic/Basic.grd) |
| [Dijkstra settling](discrete/dijkstra-settling.js) | Target-rooted minimum extraction, exact queue occurrences and filtered route witnesses | [LabelSetting.grd](../../Combinatorics/Graph/Algorithms/ShortestPath/Dijkstra/LabelSetting.grd) |
| [Breadth-first search](discrete/breadth-first.js) | Successive frontiers and shortest-path witnesses | [BreadthFirst.grd](../../Combinatorics/Graph/Algorithms/BreadthFirst/BreadthFirst.grd) |
| [Backward closure](discrete/reachability-closure.js) | Predecessor layers, forward path witnesses and closure idempotence | [Closure.grd](../../Order/Domain/Reachability/Closure.grd) |
| [Entropy](information/entropy.js) | Entropy, divergence and the support boundary | [Gibbs.grd](../../InformationTheory/Entropy/Gibbs.grd) |
| [Mutual information](information/mutual-information.js) | Fixed marginals, conditional uncertainty and equal information at agreement and opposition | [MutualInformation.grd](../../InformationTheory/Entropy/MutualInformation.grd) |
| [3-adic integer window](numbers/padic-window.js) | Exact distances and finite-window intersections of shrinking rational balls | [Valuation.grd](../../Numbers/Padic/Valuation.grd) |
| [Residual automaton](computation/residual-automaton.js) | Word reading through an accessible redundant recogniser and its reduced parity quotient | [Uniqueness.grd](../../Computability/FormalLanguage/Automaton/Minimisation/Uniqueness.grd) |
| [Reused pad posterior](../../../libraries/cryptography/assets/diagrams/cryptography/key-reuse.js) | Exact joint dependence despite identical uniform ciphertext marginals | [KeyReuse.grd](../../../libraries/cryptography/Cryptography/OneTimePad/KeyReuse.grd) |
| [Source coding](information/source-coding.js) | Expected length as entropy, source mismatch and logarithmic Kraft slack | [SourceCoding.grd](../../InformationTheory/SourceCoding.grd) |
| [Prefix decoding](information/prefix-decoding.js) | Completed codewords versus an unfinished prefix, with bit-by-bit decoding | [Prefix.grd](../../InformationTheory/Code/Prefix.grd) |
| [Cooperative core](../../../libraries/economics/assets/diagrams/games/core.js) | Coalitional claims, feasible allocations and the exact empty-core boundary | [Cooperative.grd](../../../libraries/economics/GameTheory/Cooperative.grd) |
| [Hensel lifting](algebra/hensel-coefficient.js) | How a bounded correction changes one coefficient | [Hensel](../../Algebra/Polynomial/Hensel/Basic.grd) |
| [Newton weight](algebra/newton-weight.js) | Why attaining the minimum weight preserves a lower coefficient | [Newton slopes](../../Algebra/Polynomial/Newton/Slope.grd) |
| [Infix parsing](../../../libraries/parsing/assets/diagrams/computation/infix-stacks.js) | How the operator and operand stacks preserve grouping and precedence | [Infix parser](../../../libraries/parsing/Language/Parser/Infix/Basic.grd) |
| [Pumping lemma](computation/pumping-loop.js) | A repeated state gives a non-empty loop that can be traversed any number of times | [Pumping](../../Computability/FormalLanguage/Automaton/Pumping.grd) |
| [Kempe interchange](discrete/kempe-interchange.js) | Swapping colours throughout one connected component of a two-colour subgraph | [Kempe chains](../../Combinatorics/Graph/Kempe/Basic.grd) |
| [Temporal logic](logic/ctl-continuation.js) | Why a successor can witness the next step but an eventuality needs a continuing path | [CTL](../../Logic/Temporal/CTL/Basic.grd) |
| [Schröder–Bernstein](sets/partition-bijection.js) | Combining part of one injection with the inverse of part of the other to obtain a bijection | [Partition](../../Sets/Cardinal/SchroederBernstein/Partition.grd) |

These patterns also suit geometric transformations, convergence of partial
sums, and parameter-dependent inequality or equality cases. Keep the reader's
control tied to a mathematical quantity and explain what changes as it moves.
Use an existing static TikZ or Mermaid figure when interaction adds no useful
mathematical information.

## Explanatory quality

A figure should reveal a mathematical relationship: the equal composites in
a commutative diagram, the witness in a universal property, the invariant of
an algorithm, or the error controlled by a convergence theorem. Its caption
states that relationship, and the surrounding text links to the checked
definition or result and explains the hypotheses. Label arrow directions,
relations and exceptional cases explicitly.

For an interactive figure, explain what each control varies and what the
reader should observe. Compute dependent objects from those parameters.
Where useful, expose a boundary or failure case as well as the successful
construction. A sampled graph cannot establish a universal bound: explain
the mathematical bound separately and identify numerical illustrations.

Review each figure at its normal reading size, in both themes and at a
narrow viewport. Keep labels legible, separate text from construction lines,
and avoid crossings that could suggest an unintended incidence. Colours
reinforce labels and line styles. Supply enough prose to understand the
relationship without relying on colour or motion. All explanatory prose,
captions and controls use British English.

Keep the changing picture, its controls and its result together, followed by
longer explanations. The control helpers append their shared container, so
move it beside the picture after creating all controls if necessary. Check
the actual mobile rendering: absence of page overflow does not establish
that labels are legible or that essential parts of a diagram are visible.
Announce changing mathematical outcomes through a polite, atomic status
region. Update that region only when its text changes; frame-by-frame
animation must not repeatedly announce an unchanged result.

## Factory contract

In `example.js`:

```js
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const state = { x: 0 };
    const board = ctx.createBoard({ boundingbox: [-2, 2, 2, -2] });
    board.create('point', [() => state.x, 0], {
      name: 'P', strokeColor: ctx.colours.blue, fillColor: ctx.colours.blue
    });
    ctx.text('P moves from (0, 0) to (1, 0). Use Play, Step or the progress slider.');
    const timeline = ctx.anime.createTimeline({
      autoplay: false,
      defaults: { ease: 'linear' },
      onRender: () => board.update()
    });
    timeline.add(state, { x: [0, 1], duration: 2000 });
    ctx.playback(timeline);
    return { dispose() {} };
  }
});
```

Declare only the libraries needed: `jsxgraph`, `anime`, or both. Factories run
once per occurrence with independent state. Scope DOM queries to `ctx.root`.
Never modify another figure or the surrounding documentation.

- `root` is the figure's stage element.
- `jsxgraph` and `anime` expose the declared libraries.
- `colours` supplies theme-aware CSS colours: `ink`, `muted`, the
  palette's `blue`, `red`, `green`, `amber` and `violet`, and `background`.
- `theme` and `reducedMotion` are live values.
- `createBoard(options)` creates a responsive JSXGraph SVG board and registers
  its cleanup. Set `keepaspectratio: true` for geometric constructions.
- `text(text)` adds explanatory prose and returns its paragraph element.
- `slider(label, min, max, step, initial, onInput)` creates a labelled native
  range control. It returns `{ input, set(value) }`; `set` updates the display
  without firing input. Manual input pauses the figure's playback.
- `playback(timeline, { steps: 10 })` supplies Play/Pause, Reset, and normalised seeking for
  an Anime.js timeline created with `autoplay: false`. It returns `pause()`
  and `sync()`. Reduced motion uses manual steps instead of continuous play.
  For a discrete animation, set `steps` to its number of transitions so each
  press advances one mathematical state when the transitions are equally
  spaced. The default is ten steps of equal duration.
- `listen(target, event, handler)` registers a listener and its cleanup;
  `onCleanup(fn)` registers other cleanup work.

`mount` returns an object with `dispose()` and optionally `setTheme(theme)`.
It may return a promise. The runtime frees helper-created boards, reverts
playback, and releases registered listeners and observers after `dispose`.
Mount failures keep the SVG preview visible. Animations start paused and pause
when the figure is offscreen or the document is hidden; returning does not
automatically resume them. Hidden sections initialise when revealed.

## Mathematical and presentation requirements

Animate parameters, then recompute dependent mathematical objects. Do not
animate JSXGraph's generated SVG independently of the mathematical state.
Supply sliders or buttons for actions otherwise requiring dragging. Keep
labels and prose sufficient to explain colours and mathematical hypotheses.
Treat degenerate inputs explicitly and avoid undefined numerical operations.
When Anime.js drives an object's opacity each frame, set its JSXGraph
`transitionDuration: 0`. The default CSS transitions can restart continuously
in WebKit and leave a moving object effectively transparent; the timeline
already supplies the interpolation.

Numerical output illustrates theorems; it is not checked by the kernel. State
the concrete model and do not suggest that a plotted example proves the
general result. Distinguish signed area from enclosed area, and use the exact
hypotheses of any linked theorem.

All figures share the documentation palette, card/panel surfaces, pill buttons,
and styled range controls. Use `ctx.colours` for geometry and inherit
`var(--serif)` for labels. Avoid hardcoded renderer colours and white surfaces.
Readout paragraphs may add the `figure-readout` class for the shared inset
style. The publisher inlines companion SVGs with unique IDs, so preview and
print graphics can use the same CSS tokens: `--ink`, `--card`, `--constant`,
`--operator`, and `--constructor`, with light-theme fallback values. Since
it is part of the page, a companion SVG is a still picture: publication
refuses one with a script, foreign content, an event-handler attribute or a
`javascript:` link.

The static SVG should show a representative state and have a meaningful
`title` and `desc`. Printing uses it even after mounting. The caption remains
visible on the page. Popups keep their existing first-paragraph summary;
editor hovers name the figure without executing its script.

## Validation

Run parser and publisher tests with:

```sh
opam exec -- dune build @tests/runtest-language_tests @tests/runtest-test_site
```

`make test` runs every browser suite in Chromium, using the Playwright that the
editor's npm project declares. To run one by hand after `make test` has installed
it:

```sh
node tests/presentation/figures_browser_test.cjs
```

The figure suite loads scripts over `file://` and HTTP. It checks SVG motion
and opacity during playback, independent instances of the same figure,
mathematical readouts, error handling, reduced motion, narrow layouts,
themes, printing and cleanup. It writes screenshots under `/tmp`. Also inspect
figures in Safari and with keyboard navigation. `make all` includes
`make html`, which generates the site and typesets formulae with MathJax.
Publication uses checked snapshots and does not trigger a second validation
of the whole library. Use the MCP server for library checks.

Pinned third-party assets, licence notices and SHA-256 checksums are under
`src/presentation/assets/jsxgraph/` and `src/presentation/assets/anime/`.
Update these together and rerun the browser gate when changing a release.
