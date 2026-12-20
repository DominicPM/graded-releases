/* Exact integer divisibility in a finite window; no model of a completed field. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const state = { depth: 0 }; let centre = 0, probe = 9, last = '';
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'display:grid;gap:.7rem;min-width:0');
    make('div', scene, 'Finite window: integers 0…26', 'font-size:1.2rem;font-weight:600;text-align:center');
    const condition = make('div', scene, '', 'text-align:center;font-variant-numeric:tabular-nums');
    const panels = make('div', scene, undefined, 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,210px),1fr));gap:.6rem');
    const cells = [], outer = [], inner = [];
    for (let d0 = 0; d0 < 3; d0++) {
      const panel = make('section', panels, undefined, 'border:2px dashed var(--rule);border-radius:6px;padding:.5rem;min-width:0;background:var(--card)');
      outer.push(panel); make('div', panel, `Rightmost digit ${d0}`, 'font-weight:600;text-align:center');
      for (let d1 = 0; d1 < 3; d1++) {
        const group = make('div', panel, undefined, 'border:2px dashed var(--rule);border-radius:4px;padding:.3rem;margin-top:.5rem');
        inner.push({ node: group, residue: d0 + 3 * d1 });
        make('div', group, `Ends in ${d1}${d0}`, 'font-size:.85rem;text-align:center;color:var(--muted)');
        const row = make('div', group, undefined, 'display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:.25rem;margin-top:.25rem');
        for (let d2 = 0; d2 < 3; d2++) {
          const n = d0 + 3 * d1 + 9 * d2;
          const node = make('div', row, undefined, 'border:2px solid var(--rule);border-radius:4px;padding:.25rem .05rem;text-align:center;min-width:0');
          node.dataset.integer = String(n);
          make('div', node, String(n), 'font-weight:600;font-size:1.1rem');
          make('div', node, `${d2}${d1}${d0}₃`, 'font-size:.85rem');
          const marker = make('div', node, '', 'min-height:1.3em;font-size:.85rem;font-weight:600');
          cells.push({ n, node, marker });
        }
      }
    }
    const distance = make('div', scene, '', 'font-variant-numeric:tabular-nums;padding:.6rem;border:1px solid var(--rule);border-radius:4px;background:var(--card)');
    condition.after(distance);
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const fraction = exponent => exponent === 0 ? '1' : `1/${3 ** exponent}`;
    const update = () => {
      const depth = Math.max(0, Math.min(3, Math.floor(state.depth + 1e-6)));
      const key = `${depth},${centre},${probe}`; if (key === last) return; last = key;
      const modulus = 3 ** depth, selected = cells.filter(cell => (cell.n - centre) % modulus === 0).map(cell => cell.n).sort((a, b) => a - b);
      let difference = Math.abs(centre - probe), exponent = 0;
      if (difference !== 0) while (difference % 3 === 0) { exponent++; difference /= 3; }
      const norm = centre === probe ? '0' : fraction(exponent), inside = (probe - centre) % modulus === 0;
      scene.dataset.padicState = JSON.stringify({ depth, centre, probe, selected, norm, inside });
      condition.textContent = `Depth k=${depth}; radius 3⁻ᵏ=${fraction(depth)}; n ≡ ${centre % modulus} (mod ${modulus}).`;
      for (const cell of cells) {
        const included = selected.includes(cell.n), a = cell.n === centre, b = cell.n === probe;
        cell.node.dataset.selected = String(included);
        cell.node.style.borderColor = included ? ctx.colours.blue : 'var(--rule)';
        cell.node.style.borderStyle = included ? 'solid' : 'dashed';
        cell.node.style.background = included ? 'var(--panel)' : 'var(--card)';
        cell.marker.textContent = a && b ? 'a = b' : a ? 'a' : b ? 'b' : included ? 'inside' : 'outside';
        cell.marker.style.color = a ? ctx.colours.green : b ? ctx.colours.red : included ? ctx.colours.blue : ctx.colours.muted;
      }
      const border = (node, active) => { node.style.borderColor = active ? ctx.colours.blue : 'var(--rule)'; node.style.borderStyle = active ? 'solid' : 'dashed'; };
      outer.forEach((node, residue) => border(node, depth >= 1 && centre % 3 === residue));
      inner.forEach(({ node, residue }) => border(node, depth >= 2 && centre % 9 === residue));
      distance.textContent = centre === probe ? `a=b=${centre}: the distance is |0|₃=0, so b is inside every displayed radius. The nonzero valuation formula is not used at zero.`
        : `a=${centre}, b=${probe}: |a−b|₃=${norm}, since ${Math.abs(centre - probe)}=3^${exponent} × ${difference}. Probe b is ${inside ? 'inside' : 'outside'} the displayed ball.`;
      readout.textContent = `Depth ${depth}: ${selected.length} displayed integers are inside. ${depth === 3 ? 'This single displayed integer is only a finite-window intersection. ' : ''}The full rational ball is infinite: it contains a+${modulus}j for every integer j.`;
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { depth: [0, 3], duration: 6000 });
    const playback = ctx.playback(timeline, { steps: 3 });
    ctx.slider('Centre a', 0, 26, 1, centre, value => { centre = value; update(); });
    ctx.slider('Probe b', 0, 26, 1, probe, value => { probe = value; update(); });
    const controls = ctx.root.querySelector('.figure-controls');
    const next = make('button', controls, 'Next depth'); next.type = 'button';
    ctx.listen(next, 'click', () => { playback.pause(); timeline.seek(Math.min(6000, (Math.floor(state.depth + 1e-6) + 1) * 2000)); update(); playback.sync(); });
    ctx.text('Play successively requires the last one, two and three base-three digits to match a. Digits are written in the usual order, with leading zeros, so matching starts from the right. Each outer panel fixes the rightmost digit; each smaller group fixes the last two. Solid blue borders and the word inside mark the selected integers. The labels a and b identify centre and probe independently of colour.');
    ctx.text('At depth k the display is {0,…,26} ∩ {x∈ℚ : |x−a|₃≤3⁻ᵏ}. For integers, membership is exactly congruence modulo 3ᵏ. The counts 27, 9, 3 and 1 describe this finite window only. Even at depth 3 the full ball contains a+27j for every integer j; it is never a singleton. No p-adic completion is needed for this rational illustration.');
    ctx.text('Distances are exact rational values computed by divisibility of the nonzero integer difference. Equality is handled separately by |0|₃=0; the library gives ord₃(0)=0 by convention and does not use 3⁻ord₃(0) for the absolute value at zero. For example, a=0 and b=9 have distance 1/9, whereas b=1 has distance 1. This finite animation illustrates the checked p-adic absolute value, not a proof of its general ultrametric law. Reset returns depth to 0 while preserving centre and probe; reduced motion offers exact manual depth steps.');
    ctx.root.prepend(controls, readout, scene); update(); return { dispose() {} };
  }
});
