/* An explicit epsilon–delta witness for f(y)=y², derived algebraically. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, blue, red, green, muted } = ctx.colours;
    const state = { a: .7, epsilon: .5, probe: .8 };
    const delta = () => Math.min(1, state.epsilon / (2 * Math.abs(state.a) + 1));
    const y = () => state.a + state.probe * delta();
    const board = ctx.createBoard({ boundingbox: [-1.9, 3.2, 1.9, -.95], axis: false });
    const fixed = { fixed: true, highlight: false, transitionDuration: 0 };
    board.create('polygon', [[-1.65, () => state.a ** 2 - state.epsilon], [1.65, () => state.a ** 2 - state.epsilon],
      [1.65, () => state.a ** 2 + state.epsilon], [-1.65, () => state.a ** 2 + state.epsilon]],
      { ...fixed, fillColor: red, fillOpacity: .07, borders: { visible: false }, vertices: { visible: false } });
    board.create('polygon', [[() => state.a - delta(), -.6], [() => state.a + delta(), -.6],
      [() => state.a + delta(), 2.7], [() => state.a - delta(), 2.7]],
      { ...fixed, fillColor: blue, fillOpacity: .07, borders: { visible: false }, vertices: { visible: false } });
    for (const sign of [-1, 1]) {
      board.create('segment', [[-1.65, () => state.a ** 2 + sign * state.epsilon], [1.65, () => state.a ** 2 + sign * state.epsilon]],
        { ...fixed, strokeColor: red, dash: 2 });
      board.create('segment', [[() => state.a + sign * delta(), -.6], [() => state.a + sign * delta(), 2.7]],
        { ...fixed, strokeColor: blue, dash: 2 });
    }
    board.create('arrow', [[-1.75, 0], [1.75, 0]], { ...fixed, strokeColor: muted });
    board.create('arrow', [[0, -.65], [0, 2.8]], { ...fixed, strokeColor: muted });
    board.create('text', [1.76, -.09, 'y'], { ...fixed, strokeColor: ink });
    board.create('text', [-1.55, 2.85, 'f(y) = y²'], { ...fixed, strokeColor: ink });
    board.create('text', [1.65, () => state.a ** 2 + state.epsilon + .12, 'f(a) + ε'], { ...fixed, strokeColor: red, anchorX: 'right' });
    board.create('text', [-1.65, () => state.a ** 2 - state.epsilon - .14, 'f(a) − ε'], { ...fixed, strokeColor: red });
    board.create('functiongraph', [v => v * v, -1.6, 1.6], { ...fixed, strokeColor: ink, strokeWidth: 2 });
    board.create('functiongraph', [v => v * v, () => state.a - delta(), () => state.a + delta()],
      { ...fixed, strokeColor: green, strokeWidth: 4 });
    board.create('point', [() => state.a, () => state.a ** 2], { ...fixed, name: 'A', size: 3,
      strokeColor: ink, fillColor: ink, label: { strokeColor: ink, offset: [-20, 14] } });
    board.create('point', [y, () => y() ** 2], { ...fixed, name: 'P', size: 4,
      strokeColor: green, fillColor: green, label: { strokeColor: green, offset: [10, -14] } });
    board.create('segment', [[() => state.a - delta(), -.5], [() => state.a + delta(), -.5]],
      { ...fixed, strokeColor: blue, strokeWidth: 2 });
    board.create('text', [() => state.a, -.7, 'window width 2δ'], { ...fixed, strokeColor: blue, anchorX: 'middle' });
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    ctx.text('Choose the point a and the requested tolerance ε. The response δ = min(1, ε/(2|a| + 1)) defines the blue window. Move P within it: the green portion of the parabola stays in the red output band. Play sweeps the probe through the open window; it does not change the tolerance.');
    ctx.text('Why the whole window works: if |y − a| < δ ≤ 1, then |y + a| ≤ |y − a| + 2|a| < 1 + 2|a|. Hence |y² − a²| = |y − a||y + a| < δ(1 + 2|a|) ≤ ε. This algebraic estimate, rather than plotted samples, supplies the bound. The numerical display illustrates the checked continuity criterion; it is not itself a kernel proof.');
    const update = () => {
      as.set(state.a); es.set(state.epsilon); ps.set(Number(state.probe.toFixed(3)));
      readout.textContent = `a = ${state.a.toFixed(2)}; ε = ${state.epsilon.toFixed(2)}; δ = ${delta().toFixed(4)}. Probe y = ${y().toFixed(4)}; |y − a| = ${Math.abs(y() - state.a).toFixed(4)} < δ; |y² − a²| = ${Math.abs(y() ** 2 - state.a ** 2).toFixed(4)} < ε.`;
      board.update();
    };
    const as = ctx.slider('Centre a', -.8, .8, .01, state.a, v => { state.a = v; update(); });
    const es = ctx.slider('Requested tolerance ε', .05, .9, .01, state.epsilon, v => { state.epsilon = v; update(); });
    const ps = ctx.slider('Probe position within the window', -.99, .99, .01, state.probe, v => { state.probe = v; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { probe: [-.99, .99], duration: 7000 });
    ctx.playback(timeline); update();
    return { dispose() {} };
  }
});
