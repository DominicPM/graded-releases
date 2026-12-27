/* Core constraints for a symmetric three-player transferable-utility game. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 480 380'); svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'The nonnegative efficient allocation triangle, with the region meeting all three pair claims.');
    svg.style.cssText = 'width:100%;max-width:40rem;height:auto;display:block;margin:auto;font-family:var(--serif);color:var(--ink)';
    ctx.root.appendChild(svg);
    const make = (tag, attrs) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      svg.appendChild(node); return node;
    };
    const label = (x, y, content, size = 16) => {
      const node = make('text', { x, y, fill: 'currentColor', 'font-size': size, 'text-anchor': 'middle' });
      node.textContent = content; return node;
    };
    const project = ([a, b, c]) => [60 * a + 420 * b + 240 * c, 290 * (a + b) + 50 * c];
    const points = values => values.map(value => project(value).join(',')).join(' ');
    make('polygon', { points: points([[1, 0, 0], [0, 1, 0], [0, 0, 1]]), fill: 'var(--constant)', 'fill-opacity': .06, stroke: 'var(--muted)', 'stroke-width': 1.5 });
    const feasible = make('polygon', { fill: 'var(--constructor)', 'fill-opacity': .25, stroke: 'var(--constructor)', 'stroke-width': 2.5 });
    const boundaries = [0, 1, 2].map(() => make('line', { stroke: 'var(--operator)', 'stroke-dasharray': '6 4', 'stroke-width': 1.5 }));
    const centre = make('circle', { cx: 240, cy: 210, r: 5, fill: 'var(--constructor)', stroke: 'var(--card)', 'stroke-width': 2 });
    label(60, 317, '(1, 0, 0)'); label(420, 317, '(0, 1, 0)'); label(240, 29, '(0, 0, 1)');
    label(240, 342, 'Coordinates are (x_a, x_b, x_c)', 15);
    const status = label(240, 370, '', 15);
    ctx.text('Grand worth is 1; each singleton and the empty coalition have worth 0; every pair has worth t. The whole triangle gives nonnegative efficient allocations. Dashed boundaries impose the three pair claims: each remaining coordinate must be at most 1 − t. The shaded region meets every claim.');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const state = { t: .5 }; let slider;
    const update = () => {
      const t = state.t, u = 1 - t;
      for (let i = 0; i < 3; i++) {
        const endpoints = [[u, t, 0], [u, 0, t]].map(value => { const rotated = [0, 0, 0]; value.forEach((v, j) => rotated[(j + i) % 3] = v); return project(rotated); });
        boundaries[i].setAttribute('x1', endpoints[0][0]); boundaries[i].setAttribute('y1', endpoints[0][1]);
        boundaries[i].setAttribute('x2', endpoints[1][0]); boundaries[i].setAttribute('y2', endpoints[1][1]);
      }
      let vertices = [];
      if (t <= .5) vertices = [[u, t, 0], [t, u, 0], [0, u, t], [0, t, u], [t, 0, u], [u, 0, t]];
      else if (t <= 2 / 3) vertices = [[u, u, 2 * t - 1], [2 * t - 1, u, u], [u, 2 * t - 1, u]];
      feasible.setAttribute('points', points(vertices));
      const nonempty = t <= 2 / 3;
      centre.setAttribute('visibility', nonempty ? 'visible' : 'hidden');
      status.textContent = nonempty ? (Math.abs(t - 2 / 3) < 1e-10 ? 'At t = 2/3: only the equal allocation remains' : 'Core nonempty: the equal allocation is feasible') : 'Core empty: the pair claims cannot all be met';
      const gap = 1 - 1.5 * t;
      readout.textContent = `t = ${t.toFixed(4)}; each coordinate ≤ ${u.toFixed(4)}. Balanced pair worth = 3t/2 = ${(1.5 * t).toFixed(4)}; grand worth = 1; remaining margin = ${gap.toFixed(4)}. ${nonempty ? 'The allocation (1/3, 1/3, 1/3) satisfies every claim.' : 'Adding the pair claims would require 2 ≥ 3t, which fails.'}`;
      if (slider) slider.set(Number(t.toFixed(4)));
    };
    slider = ctx.slider('Worth t of each two-player coalition', 0, 1, .001, state.t, t => { state.t = t; update(); });
    const exact = document.createElement('button'); exact.type = 'button'; exact.className = 'button'; exact.textContent = 'Set t = 2/3';
    // The shared controls container already provides themed spacing and buttons.
    slider.input.closest('.figure-controls').appendChild(exact);
    ctx.listen(exact, 'click', () => { state.t = 2 / 3; update(); });
    ctx.text('Play raises the pair worth from 1/2 to 4/5. At t = 2/3 the three boundaries meet; above it the balanced pair claims demand more than the grand worth. This is a numerical picture of one real-valued family, not a kernel-checked derivation of the general balancedness theorem.');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { t: [.5, .8], duration: 6000 });
    const playback = ctx.playback(timeline);
    ctx.listen(exact, 'click', () => playback.pause());
    update();
    return { dispose() {} };
  }
});
