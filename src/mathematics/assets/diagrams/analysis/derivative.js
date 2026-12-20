/* A concrete real example of the library's linear-approximation definition. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, blue, red, muted } = ctx.colours;
    const state = { h: 1.5 }, x = 0.7;
    const board = ctx.createBoard({ boundingbox: [-1.1, 5.2, 3.1, -0.8], axis: true,
      defaultAxes: { x: { strokeColor: muted }, y: { strokeColor: muted } } });
    const fixed = { fixed: true, highlight: false };
    board.create('functiongraph', [t => t * t, -1, 2.5], { ...fixed, strokeColor: blue, strokeWidth: 2 });
    const p = board.create('point', [x, x * x], { ...fixed, name: 'P', size: 3, strokeColor: ink, fillColor: ink });
    const q = board.create('point', [() => x + state.h, () => (x + state.h) ** 2],
      { ...fixed, name: 'Q', size: 3, strokeColor: red, fillColor: red,
        visible: () => Math.abs(state.h) > 1e-7 });
    board.create('line', [p, q], { ...fixed, strokeColor: red, strokeWidth: 2,
      visible: () => Math.abs(state.h) > 1e-7 });
    board.create('line', [() => x * x - 2 * x * x, () => 2 * x, -1],
      { ...fixed, strokeColor: ink, dash: 2, strokeWidth: 2 });
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    ctx.text('The blue curve is f(t) = t². Move h or play the secant approach. The dashed tangent has slope 2x. At h = 0 the tangent is shown; no quotient is evaluated.');
    const update = () => {
      readout.textContent = `x = ${x}; h = ${state.h.toFixed(3)}; ${state.h === 0 ? 'tangent slope' : 'secant slope'} = ${(2 * x + state.h).toFixed(3)}; remainder h² = ${(state.h ** 2).toFixed(4)}.`;
      slider?.set(Number(state.h.toFixed(3))); board.update();
    };
    const slider = ctx.slider('Displacement h', -1.5, 1.5, .01, state.h, h => { state.h = h; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { h: [1.5, 0], duration: 6000 });
    ctx.playback(timeline); update();
    return { dispose() {} };
  }
});
