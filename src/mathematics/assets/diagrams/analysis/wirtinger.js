/* Orthogonality gives exact energies for this finite harmonic family. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { blue, red, muted } = ctx.colours;
    const state = { a: 1, b: .5, c: .7 };
    const value = t => state.a * Math.cos(t) + state.b * Math.sin(t) + state.c * Math.cos(2 * t);
    const derivative = t => -state.a * Math.sin(t) + state.b * Math.cos(t) - 2 * state.c * Math.sin(2 * t);
    const board = ctx.createBoard({ boundingbox: [-3.7, 4, 3.7, -4], axis: true,
      defaultAxes: { x: { strokeColor: muted }, y: { strokeColor: muted } } });
    board.create('functiongraph', [value, -Math.PI, Math.PI], { strokeColor: blue, strokeWidth: 2 });
    board.create('functiongraph', [derivative, -Math.PI, Math.PI], { strokeColor: red, strokeWidth: 2, dash: 2 });
    ctx.text('u(t) = a cos(t) + b sin(t) + c cos(2t) (blue); u′(t) (dashed red). These periodic functions have mean zero; all displayed integrals run from −π to π. The display illustrates a finite family; the checked theorem applies to the stated class of functions with piecewise derivatives.');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const sliders = {};
    const update = () => {
      const { a, b, c } = state, mass = Math.PI * (a * a + b * b + c * c), energy = Math.PI * (a * a + b * b + 4 * c * c);
      readout.textContent = `∫u² = ${mass.toFixed(4)}; ∫u′² = ${energy.toFixed(4)}; gap = 3πc² = ${(3 * Math.PI * c * c).toFixed(4)}. ${Math.abs(c) < 1e-10 ? 'Equality: only the first harmonic remains.' : 'The second harmonic gives a strictly positive gap.'}`;
      for (const [key, slider] of Object.entries(sliders)) slider.set(Number(state[key].toFixed(3)));
      board.update();
    };
    for (const key of ['a', 'b', 'c']) sliders[key] = ctx.slider(`Coefficient ${key}`, -1, 1, .01, state[key], n => { state[key] = n; update(); });
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { c: [.7, 0], duration: 5000 });
    ctx.text('Play removes the second harmonic. Adjust a and b independently; their energies agree on both sides. The stability bound is sharp for this family: 3∫(u − S₁u)² = ∫u′² − ∫u².');
    ctx.playback(timeline); update();
    return { dispose() {} };
  }
});
