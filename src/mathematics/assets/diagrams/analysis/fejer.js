/* Normalised finite kernels; all formulas match the library's half-Dirichlet convention. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, muted, blue, red, green } = ctx.colours;
    const state = { n: 3, radius: 1 };
    const n = () => Math.max(1, Math.round(state.n));
    const dirichlet = t => {
      let s = .5;
      for (let k = 1; k <= n(); k++) s += Math.cos(k * t);
      return s / Math.PI;
    };
    const fejer = t => {
      if (Math.abs(t) < 1e-8) return (n() + 1) / (2 * Math.PI);
      return (Math.sin((n() + 1) * t / 2) / Math.sin(t / 2)) ** 2 / ((n() + 1) * 2 * Math.PI);
    };
    const board = ctx.createBoard({ boundingbox: [-3.75, 4.55, 3.75, -1.4], axis: false });
    const fixed = { fixed: true, highlight: false, transitionDuration: 0 };
    for (const sign of [-1, 1]) {
      board.create('polygon', [[() => sign * state.radius, 0], [sign * Math.PI, 0], [sign * Math.PI, 4.15], [() => sign * state.radius, 4.15]],
        { ...fixed, fillColor: blue, fillOpacity: .05, borders: { visible: false }, vertices: { visible: false } });
      board.create('segment', [[() => sign * state.radius, -.1], [() => sign * state.radius, 4.15]],
        { ...fixed, strokeColor: blue, dash: 2 });
    }
    board.create('arrow', [[-3.45, 0], [3.45, 0]], { ...fixed, strokeColor: muted });
    board.create('arrow', [[0, -.95], [0, 4.25]], { ...fixed, strokeColor: muted });
    board.create('functiongraph', [dirichlet, -Math.PI, Math.PI],
      { ...fixed, strokeColor: red, dash: 2, strokeWidth: 2 });
    board.create('functiongraph', [fejer, -Math.PI, Math.PI],
      { ...fixed, strokeColor: green, strokeWidth: 3 });
    board.create('text', [-3.35, 4.35, 'solid: Kₙ/(2π)'], { ...fixed, strokeColor: green });
    board.create('text', [-3.35, 3.95, 'dashed: Dₙ/π'], { ...fixed, strokeColor: red });
    board.create('text', [3.4, -.25, 't'], { ...fixed, strokeColor: ink });
    board.create('text', [-Math.PI, -.25, '−π'], { ...fixed, strokeColor: ink, anchorX: 'middle' });
    board.create('text', [Math.PI, -.25, 'π'], { ...fixed, strokeColor: ink, anchorX: 'middle' });
    board.create('text', [() => state.radius, -.5, 'δ'], { ...fixed, strokeColor: blue, anchorX: 'middle' });
    board.create('text', [() => -state.radius, -.5, '−δ'], { ...fixed, strokeColor: blue, anchorX: 'middle' });
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    ctx.text('Both curves have signed integral 1 on [−π, π]. The dashed Dirichlet kernel has negative lobes; averaging its first n + 1 orders produces the nonnegative solid Fejér kernel. The vertical scale stays fixed as n changes, so the growing peak is visible without rescaling.');
    ctx.text('The shaded tails are |t| ≥ δ. The exact sine-square moment of the normalised Fejér kernel is 1/(2(n + 1)). On these tails sin²(t/2) ≥ sin²(δ/2), giving the displayed mass bound. Fix δ and increase n: the bound tends to zero while total mass stays 1. A bound of 1 is valid but uninformative. Numerical curves illustrate the checked finite identities and moment theorem; the browser does not check their proofs.');
    const update = () => {
      ns.set(n()); ds.set(state.radius);
      const moment = 1 / (2 * (n() + 1));
      const bound = Math.min(1, moment / Math.sin(state.radius / 2) ** 2);
      readout.textContent = `n = ${n()}; Kₙ(0)/(2π) = ${((n() + 1) / (2 * Math.PI)).toFixed(4)}; total mass = 1. Sine-square moment = ${moment.toFixed(5)}; δ = ${state.radius.toFixed(2)}; Fejér tail mass ≤ ${(Math.ceil(bound * 1e5) / 1e5).toFixed(5)}${bound === 1 ? ' (trivial bound)' : ''}.`;
      board.update();
    };
    const ns = ctx.slider('Kernel order n', 1, 12, 1, state.n, v => { state.n = v; update(); });
    const ds = ctx.slider('Excluded radius δ', .25, 2.5, .01, state.radius, v => { state.radius = v; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { n: [3, 12], duration: 8000 });
    ctx.playback(timeline); update();
    return { dispose() {} };
  }
});
