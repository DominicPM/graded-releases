/* Fixed uniform marginals separate individual uncertainty from dependence. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg', state = { r: .6 };
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 760 350');
    svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'A binary joint distribution with uniform marginals. A stacked bar separates conditional entropy from mutual information. All values are also written below.');
    svg.style.cssText = 'display:block;width:100%;height:auto;font-family:var(--serif);font-size:18px;color:var(--ink)';
    ctx.root.append(svg);
    const make = (tag, attrs, parent = svg, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      parent.append(node); return node;
    };
    const text = (parent, x, y, value, attrs = {}) => make('text', { x, y, fill: 'currentColor', ...attrs }, parent, value);
    const table = make('g', {}), decomposition = make('g', {});
    text(table, 24, 30, 'Joint probabilities p(X, Y)');
    text(table, 116, 68, 'Y = 0', { 'text-anchor': 'middle' });
    text(table, 228, 68, 'Y = 1', { 'text-anchor': 'middle' });
    text(table, 327, 68, 'sum', { 'text-anchor': 'middle' });
    const cells = [];
    for (let i = 0; i < 2; i++) {
      text(table, 8, 138 + 94 * i, `X=${i}`);
      text(table, 327, 138 + 94 * i, '1/2', { 'text-anchor': 'middle' });
      for (let j = 0; j < 2; j++) {
        const colour = i === j ? 'var(--constant)' : 'var(--constructor)';
        const rect = make('rect', { x: 62 + 112 * j, y: 86 + 94 * i, width: 108, height: 88,
          rx: 5, fill: colour, stroke: colour, 'stroke-width': 1.5 }, table);
        const label = text(table, 116 + 112 * j, 138 + 94 * i, '', { 'text-anchor': 'middle' });
        cells.push({ rect, label, diagonal: i === j });
      }
    }
    text(table, 116, 302, '1/2', { 'text-anchor': 'middle' });
    text(table, 228, 302, '1/2', { 'text-anchor': 'middle' });
    text(table, 327, 302, '1', { 'text-anchor': 'middle' });
    text(table, 24, 337, 'Every row and column still sums to 1/2.', { 'font-size': 16 });
    text(decomposition, 408, 30, 'What does knowing X reveal?');
    text(decomposition, 408, 80, 'H(Y) = ln 2 throughout');
    const remaining = make('rect', { x: 408, y: 110, height: 38, fill: 'var(--constant)', 'fill-opacity': .2,
      stroke: 'var(--constant)', 'stroke-width': 2 }, decomposition);
    const shared = make('rect', { y: 110, height: 38, fill: 'var(--constructor)', 'fill-opacity': .2,
      stroke: 'var(--constructor)', 'stroke-width': 2, 'stroke-dasharray': '5 3' }, decomposition);
    const conditionalLabel = text(decomposition, 408, 190, '');
    const informationLabel = text(decomposition, 408, 227, '');
    text(decomposition, 408, 275, 'H(Y) = H(Y | X) + I(X; Y)', { 'font-size': 17 });
    text(decomposition, 408, 310, 'Solid: remaining uncertainty', { 'font-size': 16 });
    text(decomposition, 408, 337, 'Dashed: information supplied by X', { 'font-size': 16 });
    let narrowLayout;
    const resize = () => {
      const narrow = ctx.root.clientWidth < 650;
      if (narrow === narrowLayout) return;
      narrowLayout = narrow;
      svg.setAttribute('viewBox', narrow ? '0 0 380 710' : '0 0 760 350');
      decomposition.setAttribute('transform', narrow ? 'translate(-384 365)' : 'translate(0 0)');
    };
    if (typeof ResizeObserver !== 'undefined') {
      let resizeFrame;
      const observer = new ResizeObserver(() => {
        if (resizeFrame === undefined) resizeFrame = requestAnimationFrame(() => { resizeFrame = undefined; resize(); });
      });
      observer.observe(ctx.root);
      ctx.onCleanup(() => { observer.disconnect(); if (resizeFrame !== undefined) cancelAnimationFrame(resizeFrame); });
    }
    ctx.text('The diagonal entries are (1 + r)/4; the other entries are (1 − r)/4. Both variables remain fair binary choices. Changing r alters their relationship while preserving all four marginal probabilities. Values and logarithms are in nats.');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    const status = ctx.text(''); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    ctx.text('Try independence, certain agreement and certain opposition. Agreement and opposition reveal the same amount: knowing X determines Y in either case. The whole bar stays at ln 2; information gained replaces uncertainty remaining. This numerical family illustrates the checked finite-law results, rather than checking their proofs in the browser.');
    const h = p => p === 0 || p === 1 ? 0 : -p * Math.log(p) - (1 - p) * Math.log1p(-p);
    let slider;
    const update = () => {
      const r = state.r, conditional = h((1 + r) / 2), information = Math.max(0, Math.LN2 - conditional);
      cells.forEach(({ rect, label, diagonal }) => {
        const value = (1 + (diagonal ? r : -r)) / 4;
        rect.setAttribute('fill-opacity', .06 + .44 * value / .5);
        rect.setAttribute('data-joint-probability', String(value)); label.textContent = value.toFixed(3);
      });
      const width = 288 * conditional / Math.LN2;
      remaining.setAttribute('width', width); shared.setAttribute('x', 408 + width); shared.setAttribute('width', 288 - width);
      conditionalLabel.textContent = `H(Y | X) = ${conditional.toFixed(4)}`;
      informationLabel.textContent = `I(X; Y) = ${information.toFixed(4)}`;
      readout.textContent = `Rows: [${((1 + r) / 4).toFixed(3)}, ${((1 - r) / 4).toFixed(3)}] and [${((1 - r) / 4).toFixed(3)}, ${((1 + r) / 4).toFixed(3)}]. H(X) = H(Y) = ${Math.LN2.toFixed(4)}; H(X,Y) = ${(Math.LN2 + conditional).toFixed(4)}; I(X;Y) = ${information.toFixed(4)}.`;
      const message = Math.abs(r) < 1e-12 ? 'Independent: every joint probability is 1/4, so knowing X removes no uncertainty about Y.'
        : Math.abs(r) === 1 ? (r > 0 ? 'Certain agreement: Y = X.' : 'Certain opposition: Y = 1 − X.') + ' Conditional uncertainty is zero; mutual information is ln 2.'
          : 'Partial dependence: knowing X reduces uncertainty about Y. Both marginals remain uniform.';
      if (status.textContent !== message) status.textContent = message;
      slider?.set(Number(r.toFixed(3)));
    };
    slider = ctx.slider('Dependence parameter r', -1, 1, .01, state.r, value => { state.r = value; update(); });
    const controls = document.createElement('div'); controls.className = 'figure-playback';
    slider.input.closest('.figure-controls').append(controls);
    let playback;
    for (const [label, value] of [['Independence', 0], ['Certain agreement', 1], ['Certain opposition', -1]]) {
      const button = document.createElement('button'); button.type = 'button'; button.className = 'button'; button.textContent = label;
      controls.append(button); ctx.listen(button, 'click', () => { playback.pause(); state.r = value; update(); });
    }
    ctx.text('Play removes dependence, moving r from 0.6 to 0. At independence the entire bar is conditional uncertainty. Reset restores the initial dependent joint table.');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { r: [.6, 0], duration: 6000 });
    playback = ctx.playback(timeline);
    // Keep the changing picture, controls and numerical result together on narrow screens.
    const parameters = slider.input.closest('.figure-controls');
    ctx.root.insertBefore(parameters, svg.nextSibling);
    ctx.root.insertBefore(readout, parameters.nextSibling);
    ctx.root.insertBefore(status, readout.nextSibling);
    update(); resize();
    return { dispose() {} };
  }
});
