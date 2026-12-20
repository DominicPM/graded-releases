/* A finite signed observable illustrates moving a nonnegative density across an integral. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, muted, blue, green, red } = ctx.colours;
    const state = { first: 2, weight: 2, observable: 3, ignored: 4, normalise: false };
    const base = [.25, .5, .25], centres = [0, 1.1, 2.2], names = ['A', 'B', 'C'];
    const raw = i => base[i] * [state.first, state.weight, 0][i];
    const total = () => .25 * state.first + .5 * state.weight;
    const mass = i => raw(i) / (state.normalise && total() > 0 ? total() : 1);
    const observable = i => [1, state.observable, state.ignored][i];
    const contribution = i => observable(i) * mass(i);
    const board = ctx.createBoard({ boundingbox: [-.6, 6.95, 2.9, -2.65] });
    board.containerObj.style.height = 'clamp(360px, 60vw, 440px)';
    const fixed = { fixed: true, highlight: false, transitionDuration: 0, fontSize: 16 };
    const bar = (left, right, baseline, height, colour, dash = 0) => board.create('polygon', [
      [left, baseline], [right, baseline], [right, () => baseline + height()], [left, () => baseline + height()]
    ], { ...fixed, fillColor: colour, fillOpacity: .16, vertices: { visible: false },
      borders: { strokeColor: colour, dash, strokeWidth: 2, highlight: false } });
    board.create('text', [1.1, 6.65, 'Masses: μ dashed / ν solid'], { ...fixed, anchorX: 'middle', strokeColor: ink });
    board.create('text', [1.1, 3.0, 'Observable contributions: g × ν'], { ...fixed, anchorX: 'middle', strokeColor: ink });
    for (const baseline of [4, 0]) board.create('segment', [[-.45, baseline], [2.65, baseline]], { ...fixed, strokeColor: muted });
    centres.forEach((x, i) => {
      bar(x - .28, x - .06, 4, () => base[i], blue, 2);
      bar(x + .06, x + .28, 4, () => mass(i), green);
      bar(x - .14, x + .14, 0, () => .35 * contribution(i), red);
      board.create('text', [x - .17, 4 + base[i] + .27, base[i].toFixed(2)],
        { ...fixed, anchorX: 'middle', strokeColor: blue });
      board.create('text', [x + .17, () => 4 + mass(i) + .27, () => mass(i).toFixed(2)],
        { ...fixed, anchorX: 'middle', strokeColor: green });
      board.create('text', [x, () => .35 * contribution(i) + (contribution(i) < 0 ? -.28 : .28), () => contribution(i).toFixed(2)],
        { ...fixed, anchorX: 'middle', strokeColor: red });
      board.create('text', [x, 3.63, names[i]], { ...fixed, anchorX: 'middle', strokeColor: ink });
      board.create('text', [x, -2.35, names[i]], { ...fixed, anchorX: 'middle', strokeColor: ink });
    });
    const mode = document.createElement('button'); mode.type = 'button'; mode.textContent = 'Use probability weights';
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    ctx.text('The original atom masses are μ = (1/4, 1/2, 1/4). Density values f = (a, λ, 0) multiply them individually: raw ν = (a/4, λ/2, 0). The upper bars compare masses; the lower bars multiply the new masses by g = (1, b, c). A negative observable contributes negatively, while a density remains nonnegative.');
    ctx.text('Try changing c: its contribution stays zero because f(C) = 0. Changing λ reweights B and changes the integral. The new mass need not total 1. Probability mode divides the density by Z = a/4 + λ/2 when Z > 0; it changes the measure and the integral, not the observable. If a = λ = 0, ν is the zero measure. Its integrals are zero and probability normalisation is unavailable.');
    ctx.text('Every observable in this finite model is integrable. The displayed equality is the finite sum Σ gᵢ(fᵢμᵢ) = Σ (fᵢgᵢ)μᵢ, with the same normalisation on both sides. Numerical calculations illustrate the checked change-of-measure theorem; they do not replace its proof or cover infinite densities.');
    const update = () => {
      const sync = (slider, value) => { if (Number(slider.input.value) !== value) slider.set(value); };
      sync(as, state.first); sync(ws, Number(state.weight.toFixed(2))); sync(bs, state.observable); sync(cs, state.ignored);
      if (total() === 0) state.normalise = false;
      if (mode.disabled !== (total() === 0)) mode.disabled = total() === 0;
      for (const [attribute, value] of [['aria-disabled', String(mode.disabled)], ['aria-pressed', String(state.normalise)]]) {
        if (mode.getAttribute(attribute) !== value) mode.setAttribute(attribute, value);
      }
      const sum = centres.reduce((s, _, i) => s + contribution(i), 0);
      const weighted = state.normalise ? '∫(f/Z)g dμ' : '∫fg dμ';
      const summary = `${total() === 0 ? 'Zero measure: probability normalisation unavailable.' : state.normalise ? 'Probability mode: density f/Z.' : 'Raw density mode.'} Z = ${total().toFixed(3)}; displayed total mass = ${(state.normalise ? 1 : total()).toFixed(3)}. Contributions (A, B, C) = (${centres.map((_, i) => contribution(i).toFixed(3)).join(', ')}); ∫g dν = ${weighted} = ${sum.toFixed(3)}.`;
      if (readout.textContent !== summary) readout.textContent = summary;
      board.update();
    };
    const as = ctx.slider('Density at A: a', 0, 2, .01, state.first, v => { state.first = v; update(); });
    const ws = ctx.slider('Density at B: λ', 0, 4, .01, state.weight, v => { state.weight = v; update(); });
    const bs = ctx.slider('Observable at B: b', -2, 3, .01, state.observable, v => { state.observable = v; update(); });
    const cs = ctx.slider('Observable at zero-weight C: c', -5, 5, .01, state.ignored, v => { state.ignored = v; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { weight: [0, 4], duration: 8000 });
    const playback = ctx.playback(timeline);
    const controls = ctx.root.querySelector('.figure-controls');
    ctx.root.insertBefore(controls, readout);
    const transport = controls.querySelector('.figure-playback');
    transport.insertBefore(mode, transport.lastElementChild);
    ctx.listen(mode, 'click', () => { playback.pause(); state.normalise = !state.normalise; update(); });
    update(); return { dispose() {} };
  }
});
