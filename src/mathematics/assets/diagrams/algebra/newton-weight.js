/* One exact attained Newton weight. The animation does not compute roots.
   The zero Y^3 coefficient has no plotted finite order. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg', n = 4, k = 1;
    const coefficients = [
      { i: 0, order: 6 }, { i: 1, order: 4 },
      { i: 2, order: 3 }, { i: 4, order: 0 }
    ];
    const d = n - k, m = coefficients.find(a => a.i === k).order;
    const expanded = coefficients.map(a => ({ i: a.i, order: d * a.order }));
    const normalized = expanded.map(a => ({ i: a.i, order: a.order - m * (n - a.i) }));
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 330'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:31rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    const calculation = ctx.text(''); calculation.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const instructions = ctx.text('Play follows five exact observations. Use Previous/Next observation, an observation button, or the progress control for manual inspection. Points are indexed by the power i of Y; their heights are the indicated coefficient orders. The moving marker traces a supporting line or a coefficient shift, without assigning fractional orders to a series.');
    const zero = ctx.text('The coefficient a₃ is exactly zero: it satisfies every order lower bound and has no finite order. It is omitted from the plot throughout. All other displayed coefficients are exact monomials with coefficient 1.');
    const caveat = ctx.text('This finite example illustrates the checked definitions and order bounds. It is not kernel evaluation, a complete Newton-polygon algorithm, or a constructed Puiseux root. Ramification changes the parameter t; root scaling changes Y. Their roles remain distinct.');
    const observations = [
      ['Coefficient orders', 'P(t,Y) = Y⁴ + t³Y² + t⁴Y + t⁶.',
        'Finite orders: v₀ = 6, v₁ = 4, v₂ = 3, v₄ = 0.',
        'Plot the nonzero coefficients. The monic leading coefficient gives the point (4,0); a₃ = 0 has no plotted finite order.'],
      ['An attained supporting weight', 'For i < 4: vᵢ/(4 − i) = 3/2, 4/3, 3/2. The minimum is 4/3 at k = 1.',
        'Supporting line: v = (4/3)(4 − i). Its slope is −4/3; the positive weight ratio is 4/3.',
        'Every plotted point lies on or above this line. It touches both (1,4) and the leading point (4,0). Set d = 4 − 1 = 3 and m = v₁ = 4.'],
      ['Ramify the coefficient parameter', 'Replace t by t³. The variable Y is unchanged.',
        'Expanded orders: 18, 12, 9, 0. Required bounds 4(4 − i): 16, 12, 8, 0.',
        'Ramification multiplies each finite order by d = 3. Every bound holds, with equality at indices 1 and 4. The new supporting line has slope −4.'],
      ['Shift the coefficients down', 'Q(t,Z) = Z⁴ + tZ² + Z + t².',
        'Remaining orders: i=0: 18−16=2; i=1: 12−12=0; i=2: 9−8=1; i=4: 0−0=0.',
        'For coefficient i, remove m(4−i) initial zero coefficients. The faint points show the expanded orders; vertical segments show their shifts. The marker traces the shift at i=0.'],
      ['The attained coefficient survives', 'Q(0,Z) = Z⁴ + Z. Both indices 1 and 4 survive.',
        'Exact reconstruction: P(t³,t⁴Z) = t¹⁶ Q(t,Z).',
        'The shifted coefficients at indices 0 and 2 still have positive order, so they vanish at t=0. The attained lower coefficient and the monic leading coefficient have order zero. This does not yet construct a root or a branch.']
    ];
    const actions = make('div', ctx.root, undefined, 'figure-playback');
    actions.setAttribute('role', 'group'); actions.setAttribute('aria-label', 'Inspect Newton weight observations');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose an exact Newton weight observation');
    let current = -1, timeline, playback, marker, markerRoute;
    const state = { position: 0 }, interval = 1800;
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(4, index)) * interval);
      render(); playback.sync();
    };
    const button = (parent, text, action) => {
      const node = make('button', parent, text, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(actions, 'Previous observation', () => seek(current - 1));
    const next = button(actions, 'Next observation', () => seek(current + 1));
    const buttons = ['Orders', 'Select weight', 'Ramify t', 'Shift down', 'Reduce at t=0']
      .map((label, index) => button(choices, label, () => seek(index)));
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    function plot(index) {
      svg.replaceChildren();
      const maximum = index === 2 || index === 3 ? 20 : index === 4 ? 3 : 7;
      const data = index < 2 ? coefficients : index === 2 ? expanded : normalized;
      const x = i => 60 + 85 * i, y = v => 270 - 230 * v / maximum;
      const line = (x1, y1, x2, y2, colour = ctx.colours.muted, width = 1.5) =>
        draw('path', { d: `M${x1} ${y1} L${x2} ${y2}`, fill: 'none', stroke: colour, 'stroke-width': width });
      const label = (x, y, text, anchor = 'middle', size = 16) => draw('text', {
        x, y, 'text-anchor': anchor, fill: ctx.colours.ink, 'font-size': size
      }, text);
      const ticks = maximum === 20 ? [0, 5, 10, 15, 20] : maximum === 3 ? [0, 1, 2, 3] : [0, 2, 4, 6];
      for (const value of ticks) {
        line(55, y(value), 400, y(value), ctx.colours.muted, .6);
        label(45, y(value) + 5, value, 'end');
      }
      line(60, 30, 60, 276); line(54, 270, 405, 270);
      label(60, 20, 'order', 'middle'); label(230, 325, 'i · power of Y');
      for (let i = 0; i <= 4; i++) { line(x(i), 270, x(i), 277); label(x(i), 298, i); }
      if (index === 1 || index === 2) {
        const weight = index === 1 ? m / d : m;
        markerRoute = line(x(0), y(weight * n), x(n), y(0), ctx.colours.green, 2.5);
      } else if (index === 3) {
        for (const point of expanded) {
          draw('circle', { cx: x(point.i), cy: y(point.order), r: 4, fill: ctx.colours.background, stroke: ctx.colours.muted, 'stroke-width': 1.5 });
          const target = normalized.find(a => a.i === point.i).order;
          const segment = line(x(point.i), y(point.order), x(point.i), y(target), ctx.colours.muted, 2);
          if (point.i === 0) markerRoute = segment;
        }
      } else markerRoute = null;
      for (const point of data) {
        const attained = index > 0 && (point.i === k || point.i === n);
        draw('circle', { cx: x(point.i), cy: y(point.order), r: attained ? 7 : 5.5,
          fill: ctx.colours.background, stroke: attained ? ctx.colours.green : ctx.colours.blue, 'stroke-width': attained ? 3 : 2 });
        label(x(point.i) + (point.i === 0 ? 9 : 0), y(point.order) - 14, `(${point.i},${point.order})`, point.i === 0 ? 'start' : 'middle');
      }
      marker = draw('circle', { r: 5, fill: ctx.colours.blue, stroke: ctx.colours.background, 'stroke-width': 1.5, 'aria-hidden': 'true' });
      marker.style.display = markerRoute ? '' : 'none';
      svg.setAttribute('aria-label', `${observations[index][0]}. Plotted coefficient indices and orders: ${data.map(a => `(${a.i},${a.order})`).join(', ')}. Coefficient 3 is zero and omitted. ${observations[index][2]}`);
    }
    function render() {
      const index = Math.min(4, Math.floor(state.position + 1e-7));
      if (index !== current) {
        current = index; const observation = observations[index];
        heading.textContent = observation[0]; readout.textContent = observation[1]; calculation.textContent = observation[2];
        status.textContent = `Observation ${index + 1} of 5. ${observation[3]}`;
        previous.disabled = index === 0; next.disabled = index === 4;
        buttons.forEach((node, i) => node.setAttribute('aria-pressed', String(index === i)));
        plot(index);
      }
      if (markerRoute) {
        const point = markerRoute.getPointAtLength(markerRoute.getTotalLength() * Math.max(0, Math.min(1, state.position - index)));
        marker.setAttribute('cx', point.x); marker.setAttribute('cy', point.y);
      }
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, 4], duration: 4 * interval });
    playback = ctx.playback(timeline, { steps: 4 });
    ctx.root.append(actions, choices, ctx.root.querySelector('.figure-controls'), readout, calculation, status, instructions, zero, caveat);
    render();
    return { dispose() {} };
  }
});
