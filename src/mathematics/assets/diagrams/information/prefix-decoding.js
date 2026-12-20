/* One concrete nonempty binary prefix code, decoded a bit at a time. */
GradedDiagrams.define(document.currentScript, {
  libraries: [],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 280'); svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'Prefix-code tree: A has codeword 0, B has 10 and C has 11. The current path is highlighted and described below.');
    svg.style.cssText = 'display:block;width:100%;max-width:34rem;height:auto;margin:auto;font-family:var(--serif);color:var(--ink)';
    ctx.root.appendChild(svg);
    const make = (tag, attrs) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      svg.appendChild(node); return node;
    };
    const text = (x, y, content, size = 17) => {
      const node = make('text', { x, y, 'text-anchor': 'middle', 'font-size': size, fill: 'currentColor' });
      node.textContent = content; return node;
    };
    const edges = {
      '0': make('path', { d: 'M205 60 L90 130', fill: 'none' }),
      '1': make('path', { d: 'M235 60 L320 130', fill: 'none' }),
      '10': make('path', { d: 'M307 170 L255 225', fill: 'none' }),
      '11': make('path', { d: 'M333 170 L385 225', fill: 'none' })
    };
    text(130, 92, '0'); text(285, 90, '1'); text(265, 204, '0'); text(371, 204, '1');
    const nodes = {};
    for (const [key, x, y, label] of [['', 220, 40, 'start'], ['0', 75, 150, 'A: 0'], ['1', 320, 150, 'prefix 1'], ['10', 255, 245, 'B: 10'], ['11', 385, 245, 'C: 11']]) {
      nodes[key] = make('rect', { x: x - 46, y: y - 20, width: 92, height: 40, rx: 5 });
      text(x, y + 6, label);
    }
    const instructions = ctx.text('Use A ↦ 0, B ↦ 10 and C ↦ 11. Read one bit along an edge. Reaching a labelled leaf emits that symbol; the next bit starts a new codeword at the root. The thicker path shows the most recently read codeword or the current incomplete prefix.');
    const stream = ctx.text(''); stream.classList.add('figure-readout');
    const result = ctx.text(''); result.classList.add('figure-readout'); result.setAttribute('role', 'status'); result.setAttribute('aria-live', 'polite'); result.setAttribute('aria-atomic', 'true');
    const state = { bits: '010110', read: 0 };
    const code = { '0': 'A', '10': 'B', '11': 'C' };
    let slider, next, restart;
    const update = () => {
      let pending = '', active = ''; const decoded = [];
      for (const bit of state.bits.slice(0, state.read)) {
        pending += bit; active = pending;
        if (code[pending]) { decoded.push(code[pending]); pending = ''; }
      }
      for (const [word, edge] of Object.entries(edges)) {
        const selected = active.startsWith(word);
        edge.setAttribute('stroke', selected ? 'var(--constant)' : 'var(--muted)');
        edge.setAttribute('stroke-width', selected ? 3.5 : 1.5);
      }
      for (const [word, node] of Object.entries(nodes)) {
        const selected = word === active;
        node.setAttribute('fill', selected ? 'var(--constant)' : 'var(--card)');
        node.setAttribute('fill-opacity', selected ? .16 : 1);
        node.setAttribute('stroke', selected ? 'var(--constant)' : 'var(--muted)');
        node.setAttribute('stroke-width', selected ? 3 : 1.5);
      }
      stream.textContent = `Read: ${state.bits.slice(0, state.read) || 'none'} | Remaining: ${state.bits.slice(state.read) || 'none'}. ${state.read} of ${state.bits.length} bits.`;
      const end = state.read === state.bits.length;
      result.textContent = `Decoded symbols: ${decoded.join(' ') || 'none'}. Pending prefix: ${pending || 'empty'}. ${end ? pending ? 'The stream ends inside a codeword: the trailing 1 does not identify a complete symbol.' : 'The stream ends at a codeword boundary: decoding is complete.' : pending ? 'One more bit distinguishes B from C.' : 'The next bit begins a new codeword.'}`;
      if (slider) { slider.input.max = String(state.bits.length); slider.set(state.read); }
      for (const [node, disabled] of [[next, end], [restart, state.read === 0]]) {
        if (!node) continue; node.disabled = disabled;
        node.style.opacity = disabled ? '.55' : ''; node.style.cursor = disabled ? 'default' : '';
      }
    };
    slider = ctx.slider('Bits read', 0, state.bits.length, 1, 0, n => { state.read = n; update(); });
    const controls = slider.input.closest('.figure-controls');
    const row = label => { const node = document.createElement('div'); node.className = 'figure-playback'; node.setAttribute('role', 'group'); node.setAttribute('aria-label', label); controls.appendChild(node); return node; };
    const button = (parent, label, action) => { const node = document.createElement('button'); node.type = 'button'; node.className = 'button'; node.textContent = label; parent.appendChild(node); ctx.listen(node, 'click', action); return node; };
    const actions = row('Read the bitstream');
    next = button(actions, 'Read next bit', () => { state.read = Math.min(state.bits.length, state.read + 1); update(); });
    restart = button(actions, 'Restart', () => { state.read = 0; update(); });
    const choices = row('Choose a bitstream'); const examples = [];
    const choose = bits => {
      state.bits = bits; state.read = 0;
      for (const [node, value] of examples) {
        const selected = value === bits; node.setAttribute('aria-pressed', String(selected));
        node.style.borderColor = selected ? 'var(--accent)' : '';
        node.style.color = selected ? 'var(--accent)' : '';
        node.style.fontWeight = selected ? '600' : '';
      }
      update();
    };
    for (const [label, bits] of [['A B C A: 010110', '010110'], ['Incomplete: 01', '01'], ['Single C: 11', '11']]) {
      const node = button(choices, label, () => choose(bits));
      node.setAttribute('aria-pressed', String(bits === state.bits)); examples.push([node, bits]);
    }
    const exampleInstructions = ctx.text('Choose Incomplete: 01 and read both bits. Its final 1 has not reached a leaf and still needs another bit. Every example here uses the displayed code, with nonempty codewords.');
    // ctx.text normally precedes controls; preserve picture/control/result reading order here.
    ctx.root.append(controls, stream, result, instructions, exampleInstructions);
    choose(state.bits);
    return { dispose() {} };
  }
});
