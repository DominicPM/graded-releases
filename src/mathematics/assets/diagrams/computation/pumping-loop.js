/* Pump one actual repeated-prefix loop. Finite examples do not prove induction. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const alphabet = ['a', 'b'], transition = [[1, 1], [2, 0], [0, 2]], n = 3;
    const step = (q, symbol) => transition[q][alphabet.indexOf(symbol)];
    const trace = word => word.reduce((states, symbol) => [...states, step(states.at(-1), symbol)], [0]);
    const original = [...'aaab'], originalTrace = trace(original);
    let collision;
    for (let j = 1; j <= n && !collision; j++) for (let i = 0; i < j; i++) {
      if (originalTrace[i] === originalTrace[j]) { collision = [i, j]; break; }
    }
    if (!collision) throw new Error('Missing prefix collision in pumping illustration');
    const [i, j] = collision, x = original.slice(0, i), y = original.slice(i, j), z = original.slice(j);
    const states = [], starts = [], examples = [];
    for (let k = 0; k <= 3; k++) {
      const word = [...x, ...Array.from({ length: k }, () => y).flat(), ...z], run = trace(word);
      const example = { k, word, run }; examples.push(example); starts.push(states.length);
      for (let consumed = 0; consumed <= word.length; consumed++) states.push({ ...example, consumed });
    }
    const closed = transition.every(row => row.every(q => 0 <= q && q < n));
    if (!closed || x.length !== 0 || y.join('') !== 'aaa' || z.join('') !== 'b' || y.length === 0 || x.length + y.length > n ||
        originalTrace[j] !== originalTrace[i] || originalTrace.at(-1) !== 1 || examples.some(example => example.run.at(-1) !== originalTrace.at(-1))) throw new Error('Invalid finite pumping illustration');
    const ns = 'http://www.w3.org/2000/svg';
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    ctx.text(`Original w=aaab; prefix states ${originalTrace.slice(0, n + 1).join(', ')} repeat state 0 at positions ${i} and ${j}. Thus x=ε, y=aaa≠ε, z=b and |xy|=3=n.`);
    const input = make('div', ctx.root);
    input.style.cssText = 'display:flex;flex-wrap:wrap;gap:.5rem;margin:.8rem;font-family:var(--serif)';
    input.setAttribute('role', 'group'); input.setAttribute('aria-label', 'Actual pumped input blocks');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 375'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:31rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    const routes = {}, heads = {};
    const paths = [
      [0, 'a', 'M114 108 Q220 0 326 108'], [1, 'a', 'M334 141 L236 249'],
      [2, 'a', 'M204 249 L106 141'], [0, 'b', 'M117 120 L323 120'],
      [1, 'b', 'M326 132 Q220 218 114 132'], [2, 'b', 'M206 293 C155 352 285 352 234 293']
    ];
    for (const [q, symbol, path] of paths) {
      const key = `${q}${symbol}`;
      const route = draw('path', { d: path, fill: 'none', stroke: ctx.colours.muted, 'stroke-width': 1.5,
        'data-from': q, 'data-symbol': symbol, 'data-to': step(q, symbol) });
      routes[key] = route;
      const end = route.getPointAtLength(route.getTotalLength()), before = route.getPointAtLength(Math.max(0, route.getTotalLength() - 1));
      const length = Math.hypot(end.x - before.x, end.y - before.y), ux = (end.x - before.x) / length, uy = (end.y - before.y) / length;
      heads[key] = draw('path', { d: `M${end.x - 9 * ux + 4 * uy} ${end.y - 9 * uy - 4 * ux} L${end.x} ${end.y} L${end.x - 9 * ux - 4 * uy} ${end.y - 9 * uy + 4 * ux}`,
        fill: 'none', stroke: ctx.colours.muted, 'stroke-width': 1.5 });
    }
    for (const [a, b, label] of [[220, 47, 'a'], [299, 216, 'a'], [141, 216, 'a'], [220, 112, 'b'], [220, 203, 'b'], [220, 354, 'b']]) {
      draw('text', { x: a, y: b, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 18 }, label);
    }
    const coordinates = [[90, 120], [350, 120], [220, 270]], nodes = [];
    draw('circle', { cx: 350, cy: 120, r: 26, fill: ctx.colours.background, stroke: ctx.colours.ink, 'stroke-width': 1.5 });
    coordinates.forEach(([a, b], q) => {
      nodes.push(draw('circle', { cx: a, cy: b, r: 21, fill: ctx.colours.background, stroke: ctx.colours.ink, 'stroke-width': 1.5 }));
      draw('text', { x: a, y: b + 6, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 21 }, q);
    });
    const marker = draw('circle', { r: 5, fill: ctx.colours.blue, stroke: ctx.colours.background, 'stroke-width': 1.5, 'aria-hidden': 'true' });
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const table = ctx.text('Complete transition table: δ(0,a)=1, δ(1,a)=2, δ(2,a)=0; δ(0,b)=1, δ(1,b)=0, δ(2,b)=2. Initial state 0; accepting set {1}. All six transitions stay inside the 3-state carrier.');
    const instructions = ctx.text('Play follows k=0,1,2,3. Choose a repetition count, use Previous/Next observation, or seek with the progress control. Each highlighted chip is the next unread symbol. The moving marker follows that actual transition; the readout records only completed steps. Double circle 1 marks acceptance, which is tested after the entire word.');
    const caveat = ctx.text('The empty x is allowed; y is nonempty. Each copy of y returns to state 0, so the unchanged suffix b always starts there. The checked induction theorem quantifies over every natural k; these four computed JavaScript runs are illustrative, not kernel evaluation or a proof of that universal claim. The pumping property alone is not asserted to characterise regular languages.');
    const actions = make('div', ctx.root, undefined, 'figure-playback');
    actions.setAttribute('role', 'group'); actions.setAttribute('aria-label', 'Inspect actual consumed symbols');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose a loop repetition count');
    const state = { position: 0 }, interval = 900;
    let current = -1, timeline, playback, activeRoute;
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(states.length - 1, index)) * interval);
      render(); playback.sync();
    };
    const button = (parent, text, action) => {
      const node = make('button', parent, text, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(actions, 'Previous observation', () => seek(current - 1));
    const next = button(actions, 'Next observation', () => seek(current + 1));
    const buttons = examples.map(({ k }, index) => button(choices, `k = ${k}`, () => seek(starts[index])));
    function render() {
      const index = Math.min(states.length - 1, Math.floor(state.position + 1e-7));
      const item = states[index], q = item.run[item.consumed], done = item.consumed === item.word.length;
      if (index !== current) {
        current = index;
        heading.textContent = `k = ${item.k} · xyᵏz = ${item.word.join('')} · ${item.consumed} of ${item.word.length} symbols consumed`;
        input.replaceChildren(); make('span', input, 'x: ε');
        let position = 0;
        const block = (label, symbols) => {
          const wrapper = make('span', input); wrapper.style.cssText = 'display:inline-flex;align-items:center;gap:.25rem;border:1px solid var(--rule);border-radius:.3rem;padding:.3rem';
          make('span', wrapper, label);
          for (const symbol of symbols) {
            const chip = make('span', wrapper, symbol);
            chip.setAttribute('data-input-index', position);
            chip.style.cssText = 'padding:.15rem .35rem;border:1px solid var(--rule);border-radius:.2rem';
            if (position === item.consumed) { chip.style.borderColor = ctx.colours.blue; chip.style.borderWidth = '3px'; chip.setAttribute('aria-label', `Next symbol: ${symbol}`); }
            else if (position < item.consumed) chip.style.color = ctx.colours.muted;
            position++;
          }
        };
        if (item.k === 0) make('span', input, 'y⁰: ε (no loop symbols)');
        for (let copy = 0; copy < item.k; copy++) block(`y${copy + 1}:`, y);
        block('z:', z);
        const copies = Math.floor(Math.min(item.consumed, item.k * y.length) / y.length);
        readout.textContent = `Completed state: ${q}. Completed y copies: ${copies}/${item.k}. ${done ? `Final state ${q}; accepted: ${q === 1}.` : `Next actual transition: δ(${q},${item.word[item.consumed]})=${step(q, item.word[item.consumed])}.`}`;
        const explanation = done ? 'The unchanged suffix b has finished. The final state is the same as for the original aaab.' : item.consumed === item.k * y.length ?
          'All selected loop copies are complete, including none when k=0. The unchanged suffix b starts in state 0.' :
          `Consume the next a inside loop copy ${Math.floor(item.consumed / y.length) + 1}. A complete aaa block returns to 0.`;
        status.textContent = `Observation ${index + 1} of ${states.length}. ${explanation}`;
        activeRoute = done ? null : routes[`${q}${item.word[item.consumed]}`];
        for (const [key, route] of Object.entries(routes)) for (const node of [route, heads[key]]) {
          node.setAttribute('stroke', route === activeRoute ? ctx.colours.blue : ctx.colours.muted);
          node.setAttribute('stroke-width', route === activeRoute ? 3 : 1.5);
        }
        nodes.forEach((node, value) => { node.setAttribute('stroke', value === q ? ctx.colours.blue : ctx.colours.ink); node.setAttribute('stroke-width', value === q ? 3 : 1.5); });
        marker.style.display = activeRoute ? '' : 'none';
        svg.setAttribute('aria-label', `Three-state automaton; a cycles 0,1,2,0; b swaps 0 and 1 and fixes 2. Completed prefix state ${q}. k=${item.k}; word=${item.word.join('')}; consumed=${item.consumed}. ${done ? `Final acceptance: ${q === 1}.` : `Next symbol ${item.word[item.consumed]}.`}`);
        previous.disabled = index === 0; next.disabled = index === states.length - 1;
        buttons.forEach((node, k) => node.setAttribute('aria-pressed', String(k === item.k)));
      }
      if (activeRoute) {
        const point = activeRoute.getPointAtLength(activeRoute.getTotalLength() * Math.max(0, Math.min(1, state.position - index)));
        marker.setAttribute('cx', point.x); marker.setAttribute('cy', point.y);
      }
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, states.length - 1], duration: (states.length - 1) * interval });
    playback = ctx.playback(timeline, { steps: states.length - 1 });
    ctx.root.append(actions, choices, ctx.root.querySelector('.figure-controls'), readout, status, table, instructions, caveat);
    render();
    return { dispose() {} };
  }
});
