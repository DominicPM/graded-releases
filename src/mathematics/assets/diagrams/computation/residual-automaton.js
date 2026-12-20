/* Exact finite parity recognisers illustrating the general state-language map. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const state = { position: 0 }; let word = '101100', suffix = '', last = '';
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const svg = (tag, parent, attributes, text) => {
      const node = document.createElementNS('http://www.w3.org/2000/svg', tag);
      for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text; parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'display:grid;gap:.7rem;min-width:0');
    const input = make('div', scene, undefined, 'text-align:center;font-family:var(--serif);font-size:1.5rem;letter-spacing:.15em');
    const letters = Array.from({ length: 6 }, () => make('span', input, ''));
    const prefix = make('div', scene, '', 'text-align:center;font-variant-numeric:tabular-nums');
    const graphs = make('div', scene, undefined, 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,260px),1fr));gap:.6rem');
    const graph = (title, description) => {
      const card = make('section', graphs, undefined, 'border:1px solid var(--rule);border-radius:6px;background:var(--card);padding:.6rem;min-width:0');
      make('div', card, title, 'font-weight:600;text-align:center');
      const drawing = svg('svg', card, { viewBox: '0 0 320 260', role: 'img', 'aria-label': description, style: 'display:block;width:100%;height:auto;font-family:var(--serif)' });
      return { card, drawing };
    };
    const four = graph('Accessible, but not reduced', 'Four states count input ones modulo four. Zero loops; one advances clockwise. Initial q0; accepting q0 and q2.');
    const two = graph('Accessible and reduced', 'Two continuation-language states record even or odd parity. Zero loops; one swaps. Initial and accepting state R even.');
    const edge = (board, path, head, label, x, y) => {
      const line = svg('path', board, { d: path, fill: 'none', stroke: ctx.colours.muted, 'stroke-width': 2 });
      const arrow = svg('polygon', board, { points: head, fill: ctx.colours.muted });
      svg('text', board, { x, y, fill: ctx.colours.ink, 'text-anchor': 'middle', 'font-size': 19 }, label);
      return active => { line.setAttribute('stroke', active ? ctx.colours.red : ctx.colours.muted); arrow.setAttribute('fill', active ? ctx.colours.red : ctx.colours.muted); line.setAttribute('stroke-width', active ? 3.5 : 2); };
    };
    const fourOne = [
      edge(four.drawing, 'M105 75H215', '215,75 205,70 205,80', '1', 160, 62),
      edge(four.drawing, 'M240 100V150', '240,150 235,140 245,140', '1', 260, 131),
      edge(four.drawing, 'M215 175H105', '105,175 115,170 115,180', '1', 160, 199),
      edge(four.drawing, 'M80 150V100', '80,100 75,110 85,110', '1', 60, 131)
    ];
    const coordinates = [[80, 75], [240, 75], [240, 175], [80, 175]];
    const fourZero = coordinates.map(([x, y], i) => i < 2
      ? edge(four.drawing, `M${x-15} ${y-20}C${x-50} 16 ${x+50} 16 ${x+15} ${y-20}`, `${x+15},${y-20} ${x+13},${y-32} ${x+23},${y-27}`, '0', x, 19)
      : edge(four.drawing, `M${x+15} ${y+20}C${x+50} 234 ${x-50} 234 ${x-15} ${y+20}`, `${x-15},${y+20} ${x-13},${y+32} ${x-23},${y+27}`, '0', x, 252));
    const twoOne = [
      edge(two.drawing, 'M109 109Q160 35 211 109', '211,109 201,104 208,98', '1', 160, 65),
      edge(two.drawing, 'M211 141Q160 215 109 141', '109,141 119,146 112,152', '1', 160, 199)
    ];
    const twoZero = [
      edge(two.drawing, 'M62 110C0 75 0 175 62 140', '62,140 50,139 55,149', '0', 7, 131),
      edge(two.drawing, 'M258 140C320 175 320 75 258 110', '258,110 270,111 265,101', '0', 313, 131)
    ];
    const node = (board, x, y, label, final) => {
      const circle = svg('circle', board, { cx: x, cy: y, r: 25, fill: 'var(--card)', stroke: ctx.colours.ink, 'stroke-width': 2 });
      if (final) svg('circle', board, { cx: x, cy: y, r: 19, fill: 'none', stroke: ctx.colours.ink, 'stroke-width': 1.5 });
      const text = svg('text', board, { x, y: y + 6, fill: ctx.colours.ink, 'text-anchor': 'middle', 'font-size': 18 }, label);
      return active => { circle.setAttribute('stroke', active ? ctx.colours.blue : ctx.colours.ink); circle.setAttribute('stroke-width', active ? 4 : 2); text.textContent = active ? `${label}*` : label; text.setAttribute('font-weight', active ? '700' : '400'); };
    };
    const fourNodes = coordinates.map(([x, y], i) => node(four.drawing, x, y, `q${i}`, i % 2 === 0));
    const twoNodes = [node(two.drawing, 85, 125, 'E', true), node(two.drawing, 235, 125, 'O', false)];
    make('div', four.card, 'Initial: q₀. Accepting: q₀,q₂ (double circles). Reaching words: ε,1,11,111.', 'font-size:.9rem');
    make('div', two.card, 'Initial: E. Accepting: E (double circle). E=R_even; O=R_odd.', 'font-size:.9rem');
    const map = make('div', scene, '', 'padding:.6rem;border:1px solid var(--rule);border-radius:4px;background:var(--card);font-weight:600');
    const continuation = make('div', scene, '', 'font-variant-numeric:tabular-nums');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const ones = value => [...value].filter(symbol => symbol === '1').length;
    const update = () => {
      const stage = Math.max(0, Math.min(6, Math.floor(state.position + 1e-6)));
      const key = `${stage},${word},${suffix}`; if (key === last) return; last = key;
      const read = word.slice(0, stage), count = ones(read), q = count % 4, parity = count % 2;
      const previous = ones(word.slice(0, Math.max(0, stage - 1))), symbol = stage ? word[stage - 1] : null;
      const accepted = (count + ones(suffix)) % 2 === 0;
      scene.dataset.automatonState = JSON.stringify({ stage, word, prefix: read, q, parity, suffix, accepted });
      letters.forEach((letter, i) => { letter.textContent = word[i]; letter.style.color = i < stage ? ctx.colours.blue : ctx.colours.ink; letter.style.textDecoration = i === stage ? 'underline' : ''; letter.style.fontWeight = i < stage ? '700' : '400'; });
      prefix.textContent = `Read ${stage}/6 symbols: ${read || 'ε'}; number of 1s=${count}. Underline: next symbol; *: current states.`;
      fourNodes.forEach((paint, i) => paint(i === q)); twoNodes.forEach((paint, i) => paint(i === parity));
      fourOne.forEach((paint, i) => paint(symbol === '1' && i === previous % 4)); fourZero.forEach((paint, i) => paint(symbol === '0' && i === q));
      twoOne.forEach((paint, i) => paint(symbol === '1' && i === previous % 2)); twoZero.forEach((paint, i) => paint(symbol === '0' && i === parity));
      map.textContent = `State-language map: q${q} ↦ R_${parity ? 'odd' : 'even'}. q₀,q₂ ↦ E; q₁,q₃ ↦ O. Both current states ${parity ? 'reject' : 'accept'} the empty continuation ε.`;
      continuation.textContent = `Probe suffix v=${suffix || 'ε'} has ${ones(suffix)} ones. From q${q} and ${parity ? 'O' : 'E'}, appending v is ${accepted ? 'accepted' : 'rejected'} in both automata.`;
      readout.textContent = `Stage ${stage}: q${q} and ${parity ? 'O' : 'E'} correspond. ${stage ? `The last ${symbol} transition is thick red.` : 'Both runs start in their initial states.'} The four-state map is two-to-one, not a bijection; the two-state residual recogniser is reduced.`;
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { position: [0, 6], duration: 9000 });
    const playback = ctx.playback(timeline, { steps: 6 });
    const controls = ctx.root.querySelector('.figure-controls');
    const choices = make('div', controls, undefined, 'display:flex;flex-wrap:wrap;gap:.6rem;align-items:center;margin-top:.6rem');
    const select = (title, values) => {
      const label = make('label', choices, `${title}: `);
      const control = make('select', label, undefined, 'font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem');
      values.forEach(value => { const option = make('option', control, value || 'ε'); option.value = value; }); return control;
    };
    const words = select('Input word', ['101100', '111111', '110011', '000000']);
    const suffixes = select('Probe suffix', ['', '1', '11', '101']);
    ctx.listen(words, 'change', () => { playback.pause(); word = words.value; timeline.seek(0); update(); playback.sync(); });
    ctx.listen(suffixes, 'change', () => { playback.pause(); suffix = suffixes.value; update(); });
    const next = make('button', choices, 'Read next symbol'); next.type = 'button';
    ctx.listen(next, 'click', () => { playback.pause(); timeline.seek(Math.min(9000, (Math.floor(state.position + 1e-6) + 1) * 1500)); update(); playback.sync(); });
    ctx.text('Both automata accept exactly the binary words with an even number of 1s. The four-state recogniser is accessible: qᵢ is reached by i copies of 1, for i=0,1,2,3. It is not reduced: q₀ and q₂ have the same continuation language, as do q₁ and q₃. Closure and initial-state membership hold in both displayed carriers.');
    ctx.text('The complete continuation languages are R_even={v : the number of 1s in v is even} and R_odd={v : that number is odd}. A 0 preserves each language; a 1 swaps them. Thus the state-language map commutes with every transition and preserves acceptance. Testing the empty suffix ε distinguishes E from O, so the two-state automaton is reduced; both states are accessible. Its map to the two residual languages is a bijection.');
    ctx.text('Suffix probes display examples of the full continuation languages, not a finite test for equality of arbitrary languages. Their equality here follows from the explicit parity description. These exact finite runs illustrate the general accessible/reduced residual correspondence; the checked theorem does not assume finite state carriers or require choosing reaching words uniformly. Play reads the selected six-symbol word. Reset returns both runs to their initial states, preserving word and suffix. Reduced motion advances by one exact symbol.');
    ctx.root.prepend(controls, readout, scene); update(); return { dispose() {} };
  }
});
