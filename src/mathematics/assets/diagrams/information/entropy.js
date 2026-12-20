/* A binary family illustrates entropy and the support boundary of finite KL. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    let panel;
    const make = (tag, attrs, parent) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs || {})) node.setAttribute(key, value);
      (parent || panel || svg).appendChild(node);
      return node;
    };
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 720 390');
    svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'Binary probability weights and the entropy curve; numerical values appear below.');
    svg.style.cssText = 'width:100%;height:auto;display:block;font-family:var(--serif);color:var(--ink)';
    ctx.root.appendChild(svg);
    const probabilities = make('g', {}), curve = make('g', {});
    panel = probabilities;
    const text = (x, y, content, attrs = {}) => {
      const node = make('text', { x, y, fill: 'currentColor', 'font-size': 16, ...attrs });
      node.textContent = content; return node;
    };
    const state = { p: .8, q: .2, progress: 0 };
    const h = p => p === 0 || p === 1 ? 0 : -p * Math.log(p) - (1 - p) * Math.log1p(-p);
    const x = p => 408 + 264 * p, y = value => 284 - 280 * value;
    text(24, 30, 'Two distributions on {A, B}');
    text(24, 69, 'Solid: outcome A; dashed: outcome B', { 'font-size': 14 });
    const bars = {};
    for (const [i, name] of ['p', 'q'].entries()) {
      const top = 100 + i * 100;
      text(24, top - 12, name === 'p' ? 'Actual weights p' : 'Comparison weights q');
      bars[name] = [make('rect', { x: 24, y: top, height: 36, fill: 'var(--constant)', 'fill-opacity': .2, stroke: 'var(--constant)', 'stroke-width': 2 }),
        make('rect', { y: top, height: 36, fill: 'var(--constructor)', 'fill-opacity': .14, stroke: 'var(--constructor)', 'stroke-width': 2, 'stroke-dasharray': '5 3' })];
      bars[`${name}Label`] = text(24, top + 59, '');
    }
    panel = curve;
    text(408, 30, 'Entropy H(p), in nats');
    make('path', { d: `M ${x(0)} ${y(.74)} V ${y(0)} H ${x(1)}`, stroke: 'var(--muted)', fill: 'none' });
    make('path', { d: Array.from({ length: 201 }, (_, i) => `${i ? 'L' : 'M'} ${x(i / 200)} ${y(h(i / 200))}`).join(' '), stroke: 'var(--constant)', 'stroke-width': 2.5, fill: 'none' });
    make('line', { x1: x(0), y1: y(Math.LN2), x2: x(1), y2: y(Math.LN2), stroke: 'var(--muted)', 'stroke-dasharray': '3 4' });
    text(408, y(Math.LN2) - 9, 'ln 2: fair binary choice', { 'font-size': 14 });
    text(x(0) - 2, y(0) + 23, '0'); text(x(.5) - 11, y(0) + 23, '1/2'); text(x(1) - 5, y(0) + 23, '1');
    text(510, y(0) + 47, 'p(A)');
    const guide = make('line', { y2: y(0), stroke: 'var(--operator)', 'stroke-dasharray': '5 3' });
    const point = make('circle', { r: 5, fill: 'var(--operator)', stroke: 'var(--card)', 'stroke-width': 2 });
    const pointLabel = text(430, 355, '');
    let narrowLayout;
    const resize = () => {
      const narrow = ctx.root.getBoundingClientRect().width < 600;
      if (narrow === narrowLayout) return;
      narrowLayout = narrow;
      svg.setAttribute('viewBox', narrow ? '0 0 360 690' : '0 0 720 390');
      curve.setAttribute('transform', narrow ? 'translate(-384 310)' : 'translate(0 0)');
    };
    let resizeFrame;
    const observer = new ResizeObserver(() => {
      cancelAnimationFrame(resizeFrame); resizeFrame = requestAnimationFrame(resize);
    });
    observer.observe(ctx.root);
    ctx.onCleanup(() => { observer.disconnect(); cancelAnimationFrame(resizeFrame); }); resize();
    ctx.text('The bars each sum to one. H(p) measures uncertainty in the actual distribution. Cross-entropy measures its expected logarithmic cost when using comparison weights q; their difference is D(p ∥ q). The curve shows why a fair binary choice has the greatest entropy.');
    const readout = ctx.text(''); readout.classList.add('figure-readout'); readout.setAttribute('aria-live', 'polite');
    const support = ctx.text(''); support.classList.add('figure-readout');
    let pSlider, qSlider;
    const update = () => {
      const { p, q } = state;
      for (const name of ['p', 'q']) {
        const value = state[name];
        bars[name][0].setAttribute('width', 288 * value);
        bars[name][1].setAttribute('x', 24 + 288 * value); bars[name][1].setAttribute('width', 288 * (1 - value));
        bars[`${name}Label`].textContent = `A: ${value.toFixed(3)}; B: ${(1 - value).toFixed(3)}`;
      }
      guide.setAttribute('x1', x(p)); guide.setAttribute('x2', x(p)); guide.setAttribute('y1', y(h(p)));
      point.setAttribute('cx', x(p)); point.setAttribute('cy', y(h(p)));
      pointLabel.textContent = `H(p) = ${h(p).toFixed(4)}`;
      const supported = !(p > 0 && q === 0 || p < 1 && q === 1);
      if (supported) {
        const cross = -(p === 0 ? 0 : p * Math.log(q)) - (p === 1 ? 0 : (1 - p) * Math.log1p(-q));
        const divergence = cross - h(p);
        readout.textContent = `H(p) = ${h(p).toFixed(4)}; cross-entropy = ${cross.toFixed(4)}; D(p ∥ q) = ${Math.max(0, divergence).toFixed(4)} nats.`;
        support.textContent = p === q ? 'The distributions agree: D(p ∥ p) = 0. Zero-weight outcomes contribute zero.' : 'Support condition holds: q is positive wherever p has positive mass. Gibbs’ inequality gives D(p ∥ q) ≥ 0.';
      } else {
        readout.textContent = `H(p) = ${h(p).toFixed(4)} nats. No finite cross-entropy or KL divergence is displayed.`;
        support.textContent = 'Support condition fails: an outcome with positive p-mass has zero q-mass. Usual extended KL divergence is +∞ here. The checked total finite expression does not model this infinity, and the finite Gibbs theorem does not apply.';
      }
      if (pSlider) pSlider.set(Number(p.toFixed(3))); if (qSlider) qSlider.set(Number(q.toFixed(3)));
    };
    pSlider = ctx.slider('Actual probability p(A)', 0, 1, .01, state.p, value => { state.p = value; update(); });
    qSlider = ctx.slider('Comparison probability q(A)', 0, 1, .01, state.q, value => { state.q = value; update(); });
    ctx.text('Try p(A) = 1 and q(A) = 0 to expose the support boundary; then set both to 1. Play moves the comparison distribution from (0.2, 0.8) to the fixed actual distribution (0.8, 0.2), reaching zero divergence. The numerical illustration does not certify a theorem or establish a general equality characterisation.');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: () => {
      state.p = .8; state.q = .2 + .6 * state.progress; update();
    } });
    timeline.add(state, { progress: [0, 1], duration: 5000 });
    ctx.playback(timeline); update();
    return { dispose() {} };
  }
});
