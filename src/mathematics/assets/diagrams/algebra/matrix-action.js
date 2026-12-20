/* Real two-dimensional matrix action; intermediate points are recomputed from matrix parameters. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, muted, blue, green, red } = ctx.colours;
    const state = { x: 0, y: 1, shear: 1, scale: .5, phase: 0 };
    const input = () => [state.x, state.y];
    const sheared = () => [state.x + state.shear * state.y, state.y];
    const composed = () => [state.x + state.shear * state.y, state.scale * state.y];
    const reversed = () => [state.x + state.shear * state.scale * state.y, state.scale * state.y];
    const current = () => {
      const t = Math.min(2, Math.max(0, state.phase));
      return t <= 1 ? [state.x + t * state.shear * state.y, state.y]
        : [sheared()[0], (1 + (t - 1) * (state.scale - 1)) * state.y];
    };
    const radius = () => 1.4 * Math.max(1, ...[input(), sheared(), composed(), reversed()].flat().map(Math.abs));
    const bounds = () => [-radius(), radius(), radius(), -radius()];
    let shownRadius = radius();
    const board = ctx.createBoard({ boundingbox: bounds(), keepaspectratio: true });
    const fixed = { fixed: true, highlight: false, transitionDuration: 0 };
    board.create('arrow', [[() => -.9 * radius(), 0], [() => .9 * radius(), 0]], { ...fixed, strokeColor: muted });
    board.create('arrow', [[0, () => -.9 * radius()], [0, () => .9 * radius()]], { ...fixed, strokeColor: muted });
    board.create('text', [() => .95 * radius(), () => -.08 * radius(), 'x'], { ...fixed, strokeColor: ink });
    board.create('text', [() => .08 * radius(), () => .9 * radius(), 'y'], { ...fixed, strokeColor: ink });
    const vector = (value, colour, dash) => {
      board.create('arrow', [[0, 0], [() => value()[0], () => value()[1]]],
        { ...fixed, strokeColor: colour, dash, strokeWidth: 3, visible: () => Math.hypot(...value()) > 1e-12 });
      board.create('point', [() => value()[0], () => value()[1]],
        { ...fixed, name: '', strokeColor: colour, fillColor: colour, size: 3 });
    };
    vector(input, blue, 2); vector(sheared, green, 3); vector(composed, red, 0);
    board.create('point', [() => current()[0], () => current()[1]], { ...fixed,
      name: 'P', strokeColor: ink, fillColor: ctx.colours.background, size: 5,
      label: { offset: [12, 10], strokeColor: ink } });
    const legend = ctx.text('B(x,y) = (x + sy,y) shears horizontally; A(x,y) = (x,ay) scales vertically. Blue short-dashed: input v. Green long-dashed: Bv. Red solid: A(Bv). Hollow P follows shear first, then vertical scaling.');
    const matrices = ctx.text(''); matrices.classList.add('figure-readout');
    const identity = ctx.text(''); identity.classList.add('figure-readout');
    const comparison = ctx.text(''); comparison.classList.add('figure-readout');
    comparison.setAttribute('role', 'status'); comparison.setAttribute('aria-live', 'polite');
    comparison.setAttribute('aria-atomic', 'true');
    const sliders = {};
    const pair = value => `(${value.map(number => (Math.abs(number) < 1e-10 ? 0 : number).toFixed(3)).join(', ')})`;
    const setText = (node, value) => { if (node.textContent !== value) node.textContent = value; };
    const update = () => {
      const v = input(), bv = sheared(), abv = composed(), bav = reversed();
      const direct = [state.x + state.shear * state.y, state.scale * state.y];
      setText(matrices, `v = ${pair(v)}; Bv = ${pair(bv)}; Product AB has rows (1, ${state.shear.toFixed(3)}) and (0, ${state.scale.toFixed(3)}).`);
      setText(identity, `Direct (AB)v = ${pair(direct)}; sequential A(Bv) = ${pair(abv)}. Moving P = ${pair(current())}.`);
      const difference = state.shear * (1 - state.scale) * state.y;
      const sameMaps = Math.abs(state.shear * (1 - state.scale)) < 1e-10;
      const special = v.every(number => number === 0) ? ' Zero input: every stage stays at the origin.'
        : state.scale === 0 ? ' A collapses the vertical direction; its kernel is nontrivial.' : '';
      setText(comparison, `Reverse order B(Av) = ${pair(bav)}; difference ABv − BAv = ${pair([difference, 0])}. ${sameMaps ? 'These two matrices commute for every input.' : Math.abs(difference) < 1e-10 ? 'The outputs agree for this input, although the two matrices do not commute.' : 'The outputs differ: the two matrices do not commute.'}${special}`);
      for (const [key, slider] of Object.entries(sliders)) slider.set(state[key]);
      if (shownRadius !== radius()) { shownRadius = radius(); board.setBoundingBox(bounds(), true); }
      board.update();
    };
    for (const [key, label, min, max] of [['x', 'Input x', -1.5, 1.5], ['y', 'Input y', -1.5, 1.5],
      ['shear', 'Shear s', -1.5, 1.5], ['scale', 'Vertical scale a', -1, 1]]) {
      sliders[key] = ctx.slider(label, min, max, .05, state[key], value => { state[key] = value; update(); });
    }
    const explanation = ctx.text('The identity (AB)v = A(Bv) holds throughout. Reversing the order changes the horizontal coordinate by s(1 − a)y. Setting y = 0 makes this particular input unable to distinguish the maps; the matrices commute for all inputs only when s = 0 or a = 1. At a = 0, projection discards a coordinate. This numerical real-plane family illustrates the checked semiring identity, rather than proving it.');
    const instructions = ctx.text('Play first varies the applied shear from 0 to s, then varies the applied vertical scale from 1 to a. Reset returns P to the input, keeping your matrix and input parameters. Coincident coloured vectors represent genuinely equal values; the readouts distinguish the stages without relying on colour.');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { phase: [0, 2], duration: 6000 });
    ctx.playback(timeline);
    // Shared text helpers insert before controls; retain the task's reading order.
    ctx.root.append(ctx.root.querySelector('.figure-controls'), matrices, identity, comparison, legend, explanation, instructions);
    update();
    return { dispose() {} };
  }
});
