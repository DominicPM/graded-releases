/* Two exact error calculations illustrate the order of convergence quantifiers. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, muted, blue, red, green } = ctx.colours;
    const state = { n: 2, epsilon: .2, x: .7, power: true };
    const n = () => Math.max(1, Math.round(state.n));
    const value = x => state.power ? x ** n() : x / n();
    const board = ctx.createBoard({ boundingbox: [-.17, 1.27, 1.2, -.18], axis: false });
    const fixed = { fixed: true, highlight: false, transitionDuration: 0 };
    board.create('arrow', [[0, 0], [1.1, 0]], { ...fixed, strokeColor: muted });
    board.create('arrow', [[0, 0], [0, 1.15]], { ...fixed, strokeColor: muted });
    board.create('text', [1.1, -.04, 'x'], { ...fixed, strokeColor: ink });
    board.create('text', [-.04, 1.18, 'value'], { ...fixed, strokeColor: ink, anchorX: 'middle' });
    board.create('text', [1, -.07, '1'], { ...fixed, strokeColor: ink, anchorX: 'middle' });
    board.create('polygon', [[0, 0], [1, 0], [1, () => state.epsilon], [0, () => state.epsilon]],
      { ...fixed, fillColor: green, fillOpacity: .09, borders: { visible: false }, vertices: { visible: false } });
    board.create('segment', [[0, () => state.epsilon], [1, () => state.epsilon]],
      { ...fixed, strokeColor: green, dash: 2, strokeWidth: 2 });
    board.create('text', [.03, () => state.epsilon + .04, 'tolerance ε'], { ...fixed, strokeColor: green });
    board.create('functiongraph', [value, 0, 1], { ...fixed, strokeColor: blue, strokeWidth: 3 });
    board.create('segment', [[0, 0], [1, 0]], { ...fixed, strokeColor: ink, dash: 2, strokeWidth: 2 });
    board.create('point', [1, 1], { ...fixed, visible: () => state.power, name: 'g(1)', size: 3,
      strokeColor: ink, fillColor: ink, label: { offset: [-35, 14], strokeColor: ink } });
    board.create('point', [1, 0], { ...fixed, visible: () => state.power, name: '', size: 3,
      strokeColor: ink, fillColor: ctx.colours.background });
    board.create('point', [() => state.power ? 2 ** (-1 / n()) : 1, () => state.power ? .5 : 1 / n()],
      { ...fixed, name: 'W', size: 4, strokeColor: red, fillColor: red, label: { strokeColor: red, offset: [-20, 14] } });
    board.create('point', [() => state.x, () => value(state.x)],
      { ...fixed, name: 'P', size: 3, strokeColor: blue, fillColor: blue, label: { strokeColor: blue, offset: [10, -14] } });
    const modes = document.createElement('div');
    ctx.root.append(modes);
    const power = document.createElement('button'), linear = document.createElement('button');
    power.type = linear.type = 'button';
    power.textContent = 'Pointwise: xⁿ'; linear.textContent = 'Uniform: x/n';
    modes.append(power, linear);
    const explanation = ctx.text('');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    ctx.text('The dashed black graph is the limit (including the separate endpoint when appropriate). Blue P follows your fixed probe; red W tests the error over the whole interval. The green band is measured from zero; at x = 1 the power sequence instead has limit 1 and error zero. These real examples are numerical illustrations, not kernel-checked bounds.');
    const update = () => {
      const k = n(), e = state.epsilon, threshold = Math.floor(1 / e) + 1;
      const pointThreshold = Math.floor(Math.log(e) / Math.log(state.x)) + 1;
      ns.set(k); es.set(e); xs.set(state.x);
      power.setAttribute('aria-pressed', String(state.power)); linear.setAttribute('aria-pressed', String(!state.power));
      explanation.textContent = state.power
        ? 'For every fixed x < 1, xⁿ tends to zero. Nevertheless W moves to xₙ = 2^(−1/n), where the error stays exactly 1/2. The supremum error is 1 for every n, although it is not attained: no common threshold works for ε < 1. The fixed-probe threshold Nₓ = floor(log ε/log x) + 1 depends on x and grows without bound as x approaches 1.'
        : 'For every x in [0,1], |x/n − 0| ≤ 1/n. This exact bound works for every later index as well: N = floor(1/ε) + 1 supplies the strict inequality required by uniform convergence.';
      readout.textContent = `n = ${k}; fixed probe x = ${state.x.toFixed(2)}; probe error = ${value(state.x).toFixed(5)}. ` + (state.power
        ? `Moving witness xₙ = ${(2 ** (-1 / k)).toFixed(5)}; witness error = 0.5; supremum error = 1. For this fixed probe and ε = ${e.toFixed(2)}, Nₓ = ${pointThreshold}${pointThreshold > 80 ? ' (beyond the displayed index range)' : ''}.`
        : `Maximum error = 1/n = ${(1 / k).toFixed(5)}; ε = ${e.toFixed(2)}; common threshold N = ${threshold}. ${k >= threshold ? 'The entire tail from this index satisfies the tolerance.' : 'Increase n to the common threshold.'}`);
      board.update();
    };
    const ns = ctx.slider('Index n', 1, 80, 1, state.n, v => { state.n = v; update(); });
    const es = ctx.slider('Tolerance ε', .05, .8, .01, state.epsilon, v => { state.epsilon = v; update(); });
    const xs = ctx.slider('Fixed probe x < 1', .05, .99, .01, state.x, v => { state.x = v; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { n: [2, 80], duration: 9000 });
    const playback = ctx.playback(timeline);
    ctx.listen(power, 'click', () => { playback.pause(); state.power = true; update(); });
    ctx.listen(linear, 'click', () => { playback.pause(); state.power = false; update(); });
    update();
    return { dispose() {} };
  }
});
