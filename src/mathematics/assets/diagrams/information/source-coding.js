/* Finite prefix-code comparison in bits; browser arithmetic illustrates checked logarithmic laws. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const books = [
      { words: ['0', '10', '11'], name: 'I: 0, 10, 11 (complete)' },
      { words: ['00', '01', '1'], name: 'II: 00, 01, 1 (complete)' },
      { words: ['000', '001', '010'], name: 'III: 000, 001, 010 (incomplete)' }
    ];
    const state = { q: 0 }; let split = .5, bookIndex = 0, qSlider, splitSlider;
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'display:grid;gap:.8rem;padding:.8rem;min-width:0');
    const cards = make('div', scene, undefined, 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,180px),1fr));gap:.7rem');
    const rows = ['A', 'B', 'C'].map(symbol => {
      const card = make('section', cards, undefined, 'padding:.6rem;border:1px solid var(--rule);border-radius:6px;min-width:0;background:var(--card)');
      const title = make('div', card, '', 'font-weight:600;font-family:var(--serif);font-size:1.15rem');
      const probability = make('div', card, '', 'margin:.5rem 0 .2rem');
      const pTrack = make('div', card, undefined, 'height:12px;border:1px solid var(--rule);border-radius:2px');
      const pBar = make('div', pTrack, undefined, `height:100%;background:${ctx.colours.blue}`);
      const comparison = make('div', card, '', 'margin:.5rem 0 .2rem');
      const rTrack = make('div', card, undefined, 'height:12px;border:1px solid var(--rule);border-radius:2px');
      const rBar = make('div', rTrack, undefined, `box-sizing:border-box;height:100%;border:2px dashed ${ctx.colours.green}`);
      return { symbol, title, probability, comparison, pBar, rBar };
    });
    make('div', scene, 'Expected output length, decomposed in bits', 'font-weight:600');
    const plot = make('div', scene, undefined, 'display:flex;height:28px;border:1px solid var(--rule);background:var(--panel);overflow:hidden');
    plot.setAttribute('role', 'img');
    const entropyBar = make('div', plot, undefined, `height:100%;background:${ctx.colours.blue}`);
    const mismatchBar = make('div', plot, undefined, `height:100%;background:repeating-linear-gradient(45deg,transparent,transparent 4px,${ctx.colours.red} 4px,${ctx.colours.red} 6px)`);
    const kraftBar = make('div', plot, undefined, `height:100%;background-image:radial-gradient(${ctx.colours.green} 1.5px,transparent 1.5px);background-size:6px 6px`);
    const axis = make('div', scene, undefined, 'position:relative;height:1.2rem;font-size:.85rem');
    ['0', '1', '2', '3 bits'].forEach((label, i) => make('span', axis, label, `position:absolute;left:${100 * i / 3}%;transform:translateX(${i === 0 ? '0' : i === 3 ? '-100%' : '-50%'})`));
    const metrics = make('div', scene, '', 'font-variant-numeric:tabular-nums;overflow-wrap:anywhere');
    make('div', scene, 'Solid: entropy H. Striped: mismatch D(p‖r). Dotted: Kraft slack −log₂ Z. The unused track to the right is outside the expected length L.', 'font-size:.9rem;color:var(--muted)');
    const outcome = ctx.text(''); outcome.classList.add('figure-readout');
    outcome.setAttribute('role', 'status'); outcome.setAttribute('aria-live', 'polite'); outcome.setAttribute('aria-atomic', 'true');
    const format = value => (Math.abs(value) < 1e-10 ? 0 : value).toFixed(4);
    const update = () => {
      const words = books[bookIndex].words, lengths = words.map(word => word.length);
      const weights = lengths.map(length => 2 ** -length), Z = weights.reduce((a, b) => a + b, 0);
      const r = weights.map(weight => weight / Z), p = [state.q, (1 - state.q) * split, (1 - state.q) * (1 - split)];
      const H = p.reduce((sum, probability) => sum - (probability === 0 ? 0 : probability * Math.log2(probability)), 0);
      const D = p.reduce((sum, probability, i) => sum + (probability === 0 ? 0 : probability * Math.log2(probability / r[i])), 0);
      const L = p.reduce((sum, probability, i) => sum + probability * lengths[i], 0), K = -Math.log2(Z);
      rows.forEach((row, i) => {
        row.title.textContent = `${row.symbol} → ${words[i]} (length ${lengths[i]})`;
        row.probability.textContent = `Source p(${row.symbol}) = ${format(p[i])}`;
        row.comparison.textContent = `Length weight r(${row.symbol}) = ${format(r[i])}`;
        row.pBar.style.width = `${100 * p[i]}%`; row.rBar.style.width = `${100 * r[i]}%`;
      });
      entropyBar.style.width = `${100 * H / 3}%`; mismatchBar.style.width = `${100 * Math.max(0, D) / 3}%`; kraftBar.style.width = `${100 * K / 3}%`;
      const summary = `H = ${format(H)}; mismatch D = ${format(D)}; Kraft slack −log₂ Z = ${format(K)}; L = ${format(L)} bits. L − H = ${format(L - H)} = D − log₂ Z. Z = ${Z === 1 ? '1' : '3/8 = 0.375'}.`;
      if (metrics.textContent !== summary) metrics.textContent = summary;
      plot.setAttribute('aria-label', summary);
      scene.dataset.metrics = JSON.stringify({ p, r, H, D, L, K, Z });
      const matched = p.every((probability, i) => Math.abs(probability - r[i]) < 1e-10);
      const description = matched ? (Z === 1 ? 'Source matches the length weights, and Z=1: this example attains L=H.' : 'Source matches the length weights: mismatch vanishes, but the incomplete code still has positive Kraft slack.')
        : (Z === 1 ? 'Complete prefix code: Z=1. All length above entropy is mismatch cost.' : 'Incomplete prefix code: Z=3/8. Mismatch and logarithmic Kraft slack both contribute to length above entropy.');
      if (outcome.textContent !== description) outcome.textContent = description;
      qSlider?.set(Number(state.q.toFixed(3))); splitSlider?.set(Number(split.toFixed(3)));
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { q: [0, 1], duration: 8000 });
    const playback = ctx.playback(timeline);
    const controls = ctx.root.querySelector('.figure-controls');
    const choices = make('div', controls, undefined, 'display:flex;align-items:center;flex-wrap:wrap;gap:.6rem;margin:.6rem 0');
    const label = make('label', choices, 'Actual binary prefix code: ');
    const select = make('select', label, undefined, 'max-width:100%;font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem');
    books.forEach((book, i) => { const option = make('option', select, book.name); option.value = String(i); });
    ctx.listen(select, 'change', () => { playback.pause(); bookIndex = Number(select.value); update(); });
    const match = make('button', choices, 'Match source to length weights'); match.type = 'button';
    ctx.listen(match, 'click', () => {
      playback.pause(); const weights = books[bookIndex].words.map(word => 2 ** -word.length), Z = weights.reduce((a, b) => a + b, 0);
      split = weights[1] / (Z - weights[0]); const q = weights[0] / Z; timeline.seek(q * 8000); state.q = q; update(); playback.sync();
    });
    qSlider = ctx.slider('Source probability q = p(A)', 0, 1, .001, 0, value => { timeline.seek(value * 8000); update(); playback.sync(); });
    splitSlider = ctx.slider('Share v of remaining mass assigned to B', 0, 1, .001, split, value => { split = value; update(); });
    controls.querySelector('.figure-parameters').style.gridTemplateColumns = 'minmax(0,1fr)';
    ctx.text('Source weights are p=(q,(1−q)v,(1−q)(1−v)). Play varies q from 0 to 1 at the supplied split v. Code selection keeps the source fixed. Match source sets p=r; Reset returns q to 0. When q=1, both other source probabilities are zero and v has no effect.');
    ctx.text('Every displayed word set is prefix free. The comparison weights are rᵢ = 2^(−ℓᵢ)/Z, with Z = Σᵢ 2^(−ℓᵢ). Kraft gives Z≤1. Gibbs gives D(p‖r)≥0. Together L=H+D−log₂ Z shows why expected length bounds entropy. Values here use bits: the checked cross-entropy theorem uses natural logarithms, so divide by ln 2.');
    ctx.text('This finite numerical illustration does not prove the general coding theorem or construct an optimal code for every source. Zero probabilities contribute 0log0=0; every rᵢ stays positive. All lengths are actual codeword lengths, and displayed decimals are rounded. The dotted segment is not a probability: it is the logarithmic cost of unused Kraft mass.');
    scene.after(controls); controls.after(outcome); update(); return { dispose() {} };
  }
});
