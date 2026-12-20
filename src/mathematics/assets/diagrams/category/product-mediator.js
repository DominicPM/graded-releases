/* Finite-set product: enumerate every candidate mediator and test both triangles. */
GradedDiagrams.define(document.currentScript, {
  libraries: [],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    const f = [0, 1, 1], g = [1, 0, 1];
    const forced = f.map((a, i) => 2 * a + g[i]);
    const decode = n => [n % 4, Math.floor(n / 4) % 4, Math.floor(n / 16) % 4];
    const encode = values => values.reduce((n, value, i) => n + value * 4 ** i, 0);
    let candidate = 0, renderedCompact;
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 640 350');
    svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'A candidate map from three source points into the four pairs of a binary product. The text below lists every projected value.');
    svg.style.cssText = 'display:block;width:100%;height:auto;font-family:var(--serif);font-size:18px';
    ctx.root.appendChild(svg);
    ctx.text('X = {x₀, x₁, x₂}; A = B = {0, 1}; P = A × B. Fixed observations: f = (0, 1, 1), g = (1, 0, 1).');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('aria-live', 'polite');
    const details = ctx.text('');
    const slider = ctx.slider('Candidate function (0–63)', 0, 63, 1, candidate, n => { candidate = n; render(); });
    const controls = document.createElement('div'); controls.className = 'figure-playback';
    slider.input.closest('.figure-controls').appendChild(controls);
    const button = (label, action) => {
      const b = document.createElement('button'); b.type = 'button'; b.className = 'button'; b.textContent = label;
      controls.appendChild(b); ctx.listen(b, 'click', action);
    };
    button('Use the forced mediator', () => { candidate = encode(forced); render(); });
    button('Reset candidate', () => { candidate = 0; render(); });
    ctx.text('Try a candidate that preserves just one projection, then use the forced mediator. Requiring both coordinates removes every other possibility. This finite enumeration illustrates the universal property; it is not a kernel-checked proof of the general theorem.');
    function node(tag, attrs, text) {
      const e = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) e.setAttribute(key, value);
      if (text !== undefined) e.textContent = text;
      svg.appendChild(e); return e;
    }
    function render() {
      const values = decode(candidate), { ink, muted, blue, green, background } = ctx.colours;
      svg.replaceChildren(); slider.set(candidate);
      const compact = ctx.root.clientWidth < 500, sourceX = compact ? 45 : 80;
      renderedCompact = compact;
      svg.setAttribute('viewBox', `0 0 ${compact ? 400 : 640} 350`);
      node('text', { x: sourceX, y: 35, fill: ink, 'text-anchor': 'middle' }, 'X');
      node('text', { x: compact ? 290 : 460, y: 35, fill: ink, 'text-anchor': 'middle' }, 'P = A × B');
      node('text', { x: compact ? 155 : 260, y: 55, fill: blue, 'text-anchor': 'middle' }, 'candidate u');
      const positions = compact ? [[240, 110], [350, 110], [240, 270], [350, 270]] : [[380, 110], [535, 110], [380, 270], [535, 270]];
      for (let i = 0; i < 3; i++) {
        const y = 100 + 90 * i, [tx, ty] = positions[values[i]], correct = values[i] === forced[i];
        // Distinct bends retain legible paths when several source points share an image.
        const d = `M ${sourceX + 12} ${y} C ${180 + 25 * i} ${y}, ${tx - 90} ${ty - 30 + i * 25}, ${tx - 13} ${ty}`;
        node('path', { d, fill: 'none', stroke: correct ? green : blue, 'stroke-width': 2,
          'stroke-dasharray': correct ? 'none' : '7 5' });
        node('path', { d: `M ${tx - 21} ${ty - 5} L ${tx - 13} ${ty} L ${tx - 21} ${ty + 5}`,
          fill: 'none', stroke: correct ? green : blue, 'stroke-width': 2 });
        node('circle', { cx: sourceX, cy: y, r: 7, fill: ink });
        node('text', { x: sourceX - 18, y: y + 6, fill: ink, 'text-anchor': 'end' }, `x${'₀₁₂'[i]}`);
      }
      positions.forEach(([x, y], pair) => {
        node('circle', { cx: x, cy: y, r: 10, fill: background, stroke: muted, 'stroke-width': 2 });
        node('text', { x, y: y + 35, fill: ink, 'text-anchor': 'middle' }, `(${Math.floor(pair / 2)}, ${pair % 2})`);
      });
      const first = values.every((pair, i) => Math.floor(pair / 2) === f[i]);
      const second = values.every((pair, i) => pair % 2 === g[i]);
      readout.textContent = `Candidate ${candidate}: πA ∘ u = f ${first ? '✓' : '✗'}; πB ∘ u = g ${second ? '✓' : '✗'}. ${first && second ? 'Both triangles commute: this is the unique mediator.' : 'At least one triangle fails: this is not a mediator.'}`;
      details.textContent = values.map((pair, i) => `x${'₀₁₂'[i]} ↦ (${Math.floor(pair / 2)}, ${pair % 2}); required (${f[i]}, ${g[i]})`).join(' · ');
    }
    const valid = Array.from({ length: 64 }, (_, n) => n).filter(n => decode(n).every((v, i) => v === forced[i]));
    ctx.text(`There are 4³ = 64 candidate functions. Testing both projection equations leaves exactly ${valid.length}: candidate ${valid[0]}. Coordinates force u(x) = (f(x), g(x)) at each source point.`);
    if (typeof ResizeObserver !== 'undefined') {
      let resizeFrame;
      const observer = new ResizeObserver(() => {
        if ((ctx.root.clientWidth < 500) !== renderedCompact && resizeFrame === undefined) {
          resizeFrame = requestAnimationFrame(() => { resizeFrame = undefined; render(); });
        }
      });
      observer.observe(ctx.root);
      ctx.onCleanup(() => { observer.disconnect(); if (resizeFrame !== undefined) cancelAnimationFrame(resizeFrame); });
    }
    render();
    return { dispose() {}, setTheme() { render(); } };
  }
});
