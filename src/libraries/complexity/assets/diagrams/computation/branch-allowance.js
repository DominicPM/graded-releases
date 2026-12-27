/* Finite native-control example on one blank tape: acceptance is separate from an all-prefix allowance. */
GradedDiagrams.define(document.currentScript, {
  libraries: [],
  mount(ctx) {
    let bound = 3, looping = false;
    const { ink, green, red } = ctx.colours;
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 560 390'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;font-family:var(--serif);color:var(--ink)'; ctx.root.append(svg);
    const el = (tag, attrs, value) => {
      const node = document.createElementNS(ns, tag);
      Object.entries(attrs).forEach(([key, item]) => node.setAttribute(key, item));
      if (value !== undefined) node.textContent = value; svg.append(node); return node;
    };
    const text = (x, y, value, size = 19) => el('text', { x, y, fill: 'currentColor', 'font-size': size, 'text-anchor': 'middle' }, value);
    const points = { q: [280, 48], a: [110, 150], u: [390, 150], v: [390, 225], r: [390, 300] };
    const arrow = (source, target, colour) => {
      const [x, y] = points[source], [xx, yy] = points[target], length = Math.hypot(xx - x, yy - y);
      const ux = (xx - x) / length, uy = (yy - y) / length;
      const sx = x + ux * 24, sy = y + uy * 24, tx = xx - ux * 24, ty = yy - uy * 24;
      return el('path', { d: `M${sx} ${sy}L${tx} ${ty}M${tx - ux * 10 + uy * 5} ${ty - uy * 10 - ux * 5}L${tx} ${ty}L${tx - ux * 10 - uy * 5} ${ty - uy * 10 + ux * 5}`, fill: 'none', stroke: colour, 'stroke-width': 2 });
    };
    arrow('q', 'a', green);
    const edges = [arrow('q', 'u', ink), arrow('u', 'v', ink), arrow('v', 'r', ink)];
    const loop = el('path', { d: 'M410 290C490 225 490 370 411 310M420 303L411 310L422 316', fill: 'none', stroke: ink, 'stroke-width': 2 });
    const loopLabel = text(484, 260, '', 15);
    Object.entries(points).forEach(([name, [cx, cy]]) => {
      el('circle', { cx, cy, r: 22, fill: 'var(--card)', stroke: name === 'a' ? green : ink, 'stroke-width': 2 });
      if (name === 'a') el('circle', { cx, cy, r: 17, fill: 'none', stroke: green });
      text(cx, cy + 7, name, 24);
    });
    text(280, 15, 'Empty input; blank tape 0', 18);
    text(110, 194, 'accepting halt'); text(305, 119, 'depth', 15);
    [150, 225, 300].forEach((y, i) => text(305, y + 6, String(i + 1), 17));
    const terminal = text(390, 365, 'nonaccepting halt', 18);
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const witness = ctx.text('');
    ctx.text('Every arrow is one instruction: write 0 and stay on the same blank tape. Two rows match q, so either branch can be chosen. State a is accepting and has no instruction. The right branch either halts at r or repeats there. Green always shows a genuine accepting branch; red shows one prefix exceeding the claimed allowance.');
    const update = () => {
      const valid = !looping && bound >= 3;
      const length = bound + 1;
      const prefix = ['q', 'u', 'v', 'r'].slice(0, Math.min(4, length + 1));
      if (looping && length > 3) prefix.push(...Array(length - 3).fill('r'));
      edges.forEach((edge, i) => {
        const highlighted = !valid && i < length;
        edge.setAttribute('stroke', highlighted ? red : ink); edge.setAttribute('stroke-width', highlighted ? 4 : 2);
      });
      loop.style.display = looping ? '' : 'none'; loopLabel.style.display = looping ? '' : 'none';
      loop.setAttribute('stroke', length > 3 ? red : ink);
      loop.setAttribute('stroke-width', length > 3 ? 4 : 2);
      loopLabel.textContent = length > 3 ? `${length - 3} repeats` : 'repeat';
      terminal.textContent = looping ? 'nonaccepting loop' : 'nonaccepting halt';
      readout.textContent = `Acceptance: yes, via q → a. Claimed allowance: ${bound} instructions. All-branch condition: ${valid ? 'holds' : 'fails'}. ${looping ? 'No finite allowance bounds the loop.' : 'The longest actual branch prefix has 3 instructions.'}`;
      witness.textContent = valid ? 'Certificate: every actual path ends at a after 1 instruction or r after 3; every prefix is therefore at most 3.' : `Counterexample prefix: ${prefix.join(' → ')}; length ${length} > allowance ${bound}. This prefix exists in the unchanged transition graph.`;
      toggle.textContent = looping ? 'Remove nonaccepting loop' : 'Add nonaccepting loop'; toggle.setAttribute('aria-pressed', String(looping));
      svg.setAttribute('aria-label', readout.textContent + ' ' + witness.textContent);
    };
    const toggle = document.createElement('button'); toggle.type = 'button'; toggle.style.margin = '.75rem 0'; ctx.root.append(toggle);
    ctx.listen(toggle, 'click', () => { looping = !looping; update(); });
    const allowance = ctx.slider('Claimed instruction allowance', 0, 6, 1, bound, value => { bound = value; update(); });
    ctx.text('The allowance checks all actual prefixes; it never removes transitions or defines acceptance by a cutoff. This finite JavaScript model illustrates branch_accepts and nondeterministic_in_bound on one empty input. The checked class definition additionally quantifies over every binary input, and its equivalence with certificate-based NP is a separate, unfinished simulation obligation.');
    const controlPanel = allowance.input.closest('.figure-controls');
    allowance.input.closest('.figure-parameters').style.gridTemplateColumns = 'minmax(0, 1fr)';
    controlPanel.prepend(toggle); svg.after(controlPanel);
    update(); return { dispose() {} };
  }
});
