/* One bounded polynomial Hensel coefficient step over Q.
   Factors use denominator 2; all convolution entries use denominator 4. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const multiply = (a, b) => {
      const result = Array(a.length + b.length - 1).fill(0);
      a.forEach((x, i) => b.forEach((y, j) => { result[i + j] += x * y; }));
      return result;
    };
    const add = (a, b) => Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] || 0) + (b[i] || 0));
    const fraction = numerator => ({ 1: '¼', 2: '½', 3: '¾', 4: '1' }[numerator] || `${numerator}/4`);
    const polynomial = coefficients => {
      const terms = [];
      for (let i = coefficients.length - 1; i >= 0; i--) {
        const value = coefficients[i]; if (!value) continue;
        const variable = i === 0 ? '' : i === 1 ? 'Y' : 'Y²';
        const magnitude = Math.abs(value) === 4 && variable ? '' : fraction(Math.abs(value));
        terms.push(`${terms.length ? value < 0 ? ' − ' : ' + ' : value < 0 ? '−' : ''}${magnitude}${variable}`);
      }
      return terms.join('') || '0';
    };
    const G = [[-2, 2], [-1]], H = [[2, 2], [1]];
    const cells = [[0, 0], [0, 1], [1, 0], [1, 1]].map(([i, j]) => ({ i, j, values: multiply(G[i], H[j]) }));
    const product = [cells[0].values, add(cells[1].values, cells[2].values), cells[3].values];
    const target = [[-4, 0, 4], [-4], [0]];
    const residual = product.map((values, degree) => add(target[degree], values.map(value => -value)));
    const ns = 'http://www.w3.org/2000/svg';
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 410'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:32rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const factors = ctx.text(''); factors.classList.add('figure-readout');
    const equation = ctx.text(''); equation.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const observations = [
      ['Start with the constant factors', 'Over ℚ: P(t,Y)=Y²−1−t; G₀=Y−1; H₀=Y+1.',
        'Bézout orientation: A₀G₀+B₀H₀=1, with A₀=−½ and B₀=½.',
        'The product G₀H₀=Y²−1 matches the t⁰ coefficient. There is no t¹ term yet.'],
      ['Read the next coefficient error', 'The target coefficient P₁(Y) is −1.',
        'E₁=P₁−(interior convolution)=−1−0=−1.',
        'At parameter index 1 the interior convolution is empty. The correction solver must supply the missing coefficient −1.'],
      ['Solve the bounded correction', 'Choose U=−½ and V=½. Both are constant polynomials: degree < 1.',
        'UH₀+VG₀=−½(Y+1)+½(Y−1)=−1=E₁.',
        'These are corrections to different factors: G≤1=G₀+tU and H≤1=H₀+tV. The new convolution grid includes every term of their product.'],
      ['Match the t¹ coefficient', 'G≤1=Y−1−½t; H≤1=Y+1+½t.',
        `Coefficient of t¹: ${polynomial(product[1])}. The Y terms from UH₀ and VG₀ cancel.`,
        'The two cells whose parameter indices sum to 1 contribute to the same t¹ column. Their sum matches P₁ exactly.'],
      ['Keep the higher coefficient visible', 'The product also contains t²UV, with UV=−¼.',
        `At t²: target ${polynomial(target[2])}; product ${polynomial(product[2])}; residual ${polynomial(residual[2])}.`,
        'The t² contribution must not be discarded as an exact identity: G≤1H≤1=P−¼t², so P−G≤1H≤1=¼t².'],
      ['The corrected prefix is preserved', 'G≤1H≤1=Y²−1−t−¼t².',
        'Agreement holds modulo t²: the t⁰ and t¹ coefficients are correct; residual = ¼t².',
        'The coefficients at positive powers of t still have degree below 1 in Y, so both factors stay monic of degree 1. This single coefficient step leaves the t² error for a later step; it is not a complete factorisation or a root construction.']
    ];
    const instructions = ctx.text('Play inspects one coefficient correction. Use Previous/Next observation, a named observation, or the progress control to step manually. Grid rows are coefficients of G≤1, columns are coefficients of H≤1. Each cell contributes to parameter degree i+j; moving markers follow the indicated convolution terms into their sum.');
    const caveat = ctx.text('All displayed arithmetic is exact rational arithmetic. This JavaScript illustration is not kernel evaluation. It follows the bounded coefficient recurrence, rather than asserting a quadratic precision-doubling step or completion of the infinite lift.');
    const actions = make('div', ctx.root, undefined, 'figure-playback');
    actions.setAttribute('role', 'group'); actions.setAttribute('aria-label', 'Inspect the Hensel coefficient correction');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose a Hensel coefficient observation');
    const state = { position: 0 }, interval = 1800;
    let current = -1, timeline, playback, routes = [], markers = [];
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(5, index)) * interval);
      render(); playback.sync();
    };
    const button = (parent, text, action) => {
      const node = make('button', parent, text, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(actions, 'Previous observation', () => seek(current - 1));
    const next = button(actions, 'Next observation', () => seek(current + 1));
    const buttons = ['Initial factors', 'Coefficient error', 'Solve correction', 'Match t¹', 'Inspect t²', 'Preserved prefix']
      .map((text, index) => button(choices, text, () => seek(index)));
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    function plot(index) {
      svg.replaceChildren(); routes = []; markers = [];
      const corrected = index >= 2;
      const label = (x, y, text, size = 16) => draw('text', { x, y, 'text-anchor': 'middle', 'font-size': size, fill: ctx.colours.ink }, text);
      const paths = ['M90 87 L75 87 L75 285 L80 294', 'M255 87 L247 87 L247 215 L225 294', 'M165 202 L225 294', 'M330 202 L370 294'];
      const active = index === 3 ? [1, 2] : index === 4 ? [3] : [];
      paths.forEach((path, i) => {
        const route = draw('path', { d: path, fill: 'none', stroke: active.includes(i) ? ctx.colours.blue : ctx.colours.muted,
          'stroke-width': active.includes(i) ? 2.5 : 1.3, opacity: corrected || i === 0 ? 1 : .3 });
        if (active.includes(i)) routes.push(route);
      });
      label(165, 28, 'H₀=Y+1'); label(330, 28, corrected ? 'tV=½t' : 'tV (not added)');
      label(43, 96, 'G₀', 18); label(43, 116, 'Y−1');
      label(43, 176, corrected ? 'tU' : 'tU?', 18); if (corrected) label(43, 196, '−½t');
      for (let c = 0; c < cells.length; c++) {
        const cell = cells[c], x = 90 + 165 * cell.j, y = 52 + 80 * cell.i;
        const selected = active.includes(c);
        draw('rect', { x, y, width: 150, height: 70, rx: 6, fill: ctx.colours.background,
          stroke: selected ? ctx.colours.blue : ctx.colours.muted, 'stroke-width': selected ? 2.5 : 1.3 });
        label(x + 75, y + 25, `t-degree ${cell.i + cell.j}`);
        label(x + 75, y + 51, corrected || c === 0 ? polynomial(cell.values) : 'not added', 18);
      }
      for (let degree = 0; degree < 3; degree++) {
        const x = [80, 225, 370][degree];
        const value = corrected ? product[degree] : degree === 0 ? product[0] : [0];
        draw('rect', { x: x - 60, y: 294, width: 120, height: 70, rx: 6, fill: ctx.colours.background,
          stroke: index === 3 && degree === 1 ? ctx.colours.green : index === 4 && degree === 2 ? ctx.colours.red : ctx.colours.muted, 'stroke-width': 2 });
        label(x, 317, `t${['⁰', '¹', '²'][degree]}`); label(x, 345, polynomial(value), 18);
        label(x, 391, `target: ${polynomial(target[degree])}`, 16);
      }
      for (const route of routes) markers.push(draw('circle', { r: 5, fill: ctx.colours.blue, stroke: ctx.colours.background, 'stroke-width': 1.5, 'aria-hidden': 'true' }));
      const displayed = corrected ? product : [product[0], [0], [0]];
      svg.setAttribute('aria-label', `Convolution of factor prefixes. Product coefficients at t⁰,t¹,t²: ${displayed.map(polynomial).join('; ')}. Target: Y²−1; −1; 0. ${observations[index][2]}`);
    }
    function render() {
      const index = Math.min(5, Math.floor(state.position + 1e-7));
      if (index !== current) {
        current = index; const item = observations[index];
        heading.textContent = item[0]; factors.textContent = item[1]; equation.textContent = item[2];
        status.textContent = `Observation ${index + 1} of 6. ${item[3]}`;
        previous.disabled = index === 0; next.disabled = index === 5;
        buttons.forEach((node, i) => node.setAttribute('aria-pressed', String(index === i)));
        plot(index);
      }
      routes.forEach((route, i) => {
        const point = route.getPointAtLength(route.getTotalLength() * Math.max(0, Math.min(1, state.position - index)));
        markers[i].setAttribute('cx', point.x); markers[i].setAttribute('cy', point.y);
      });
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, 5], duration: 5 * interval });
    playback = ctx.playback(timeline, { steps: 5 });
    ctx.root.append(actions, choices, ctx.root.querySelector('.figure-controls'), factors, equation, status, instructions, caveat);
    render();
    return { dispose() {} };
  }
});
