/* Paired finite tape descriptors, with an exact finite certificate for equal exterior-blank contents. */
GradedDiagrams.define(document.currentScript, {
  libraries: [],
  mount(ctx) {
    let word = [1, 0, 1], padding = 2, head = 0, moves = 0;
    let tapes;
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 560 300'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;font-family:var(--serif);color:var(--ink)';
    ctx.root.append(svg);
    const el = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      Object.entries(attrs).forEach(([k, v]) => node.setAttribute(k, v));
      if (text !== undefined) node.textContent = text;
      svg.append(node); return node;
    };
    const text = (x, y, value, size = 19) => el('text', { x, y, fill: 'currentColor', 'font-size': size }, value);
    const cells = ['A: ordinary loading', 'B: explicitly padded loading'].map((title, row) => {
      const y = 58 + row * 140;
      text(18, y - 38, title, 21);
      return Array.from({ length: 7 }, (_, i) => {
        const x = 20 + i * 76, offset = i - 3;
        text(x + 32, y - 10, `${offset > 0 ? '+' : ''}${offset}`, 15).setAttribute('text-anchor', 'middle');
        const box = el('rect', { x, y, width: 64, height: 55, rx: 3, fill: 'var(--card)', stroke: 'currentColor', 'stroke-width': i === 3 ? 4 : 1 });
        const label = text(x + 32, y + 36, '0', 28); label.setAttribute('text-anchor', 'middle');
        if (i === 3) {
          box.setAttribute('stroke', row === 0 ? 'var(--constant)' : 'var(--constructor)');
          text(x + 32, y + 79, 'scanned', 15).setAttribute('text-anchor', 'middle');
        }
        return { box, label, offset };
      });
    });
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const descriptors = [ctx.text(''), ctx.text('')];
    ctx.text('Offsets are relative to the current head. Solid side cells belong to that descriptor’s stored lists; dashed side cells are supplied by the exterior blank 0. Apply the same movement or write to both descriptors. Their stored lists can differ while every represented cell still agrees.');
    const observe = (tape, offset) => offset === 0 ? tape.read : (offset < 0 ? tape.left[-offset - 1] : tape.right[offset - 1]) ?? 0;
    const list = xs => `[${xs.join(', ')}]`;
    const update = () => {
      const extent = Math.max(...tapes.flatMap(t => [t.left.length, t.right.length]));
      let equal = tapes[0].read === tapes[1].read;
      for (let i = 1; i <= extent; i++) equal &&= observe(tapes[0], -i) === observe(tapes[1], -i) && observe(tapes[0], i) === observe(tapes[1], i);
      const identical = JSON.stringify(tapes[0]) === JSON.stringify(tapes[1]);
      tapes.forEach((t, row) => {
        cells[row].forEach(({ box, label, offset }) => {
          label.textContent = observe(t, offset);
          const stored = offset === 0 || (offset < 0 ? -offset <= t.left.length : offset <= t.right.length);
          box.setAttribute('stroke-dasharray', stored ? 'none' : '4 4');
        });
        descriptors[row].textContent = `${row ? 'B' : 'A'}: left = ${list(t.left)}; read = ${t.read}; right = ${list(t.right)}.`;
      });
      const certificate = extent ? `scanned cell and offsets ±1…±${extent} ${equal ? 'agree' : 'differ'}; outside both stored windows every cell is 0` : 'the scanned cells agree and both side windows are empty, so every side cell is 0';
      readout.textContent = `Head displacement ${head}; movements ${moves}; contents ${equal ? 'agree at every position' : 'differ'}; descriptors ${identical ? 'are identical' : 'differ'}. Finite certificate: ${certificate}.`;
      svg.setAttribute('aria-label', `Two tape descriptions at head displacement ${head}. ${readout.textContent}`);
    };
    const reset = () => {
      const base = { left: [], read: word[0] ?? 0, right: word.slice(1) };
      tapes = [base, { left: Array(padding).fill(0), read: base.read, right: [...base.right, ...Array(padding).fill(0)] }];
      head = 0; moves = 0; update();
    };
    const controls = document.createElement('div');
    controls.style.cssText = 'display:flex;flex-wrap:wrap;gap:.5rem;margin:.75rem 0'; ctx.root.append(controls);
    const button = (title, action) => {
      const node = document.createElement('button'); node.type = 'button'; node.textContent = title;
      controls.append(node); ctx.listen(node, 'click', action);
    };
    const move = direction => {
      tapes = tapes.map(t => direction < 0
        ? { left: t.left.slice(1), read: t.left[0] ?? 0, right: [t.read, ...t.right] }
        : { left: [t.read, ...t.left], read: t.right[0] ?? 0, right: t.right.slice(1) });
      head += direction; moves++; update();
    };
    button('Move both left', () => move(-1)); button('Move both right', () => move(1));
    button('Write 0 in both', () => { tapes.forEach(t => { t.read = 0; }); update(); });
    button('Write 1 in both', () => { tapes.forEach(t => { t.read = 1; }); update(); });
    button('Reset to 101', () => { word = [1, 0, 1]; reset(); });
    button('Reset to blank tape', () => { word = []; reset(); });
    const paddingControl = ctx.slider('Initial blank padding on each side of B', 0, 4, 1, padding, value => { padding = value; reset(); });
    ctx.text('This exact finite JavaScript model illustrates same_contents_load_padding, same_contents_move_left, same_contents_move_right and same_contents_write. Movement preserves the relation when applied to both tapes; it does not say that moving just one head preserves head-relative contents. The finite certificate covers all stored side cells, and both exteriors are blank by construction. The browser computation itself is not a kernel proof.');
    const controlPanel = paddingControl.input.closest('.figure-controls');
    paddingControl.input.closest('.figure-parameters').style.gridTemplateColumns = 'minmax(0, 1fr)';
    controlPanel.prepend(controls); svg.after(controlPanel);
    reset(); return { dispose() {} };
  }
});
