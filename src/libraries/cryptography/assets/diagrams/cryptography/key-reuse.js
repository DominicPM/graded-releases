/* Exhaustive two-bit experiments with exact integer counts; no sampling. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const state = { observation: 0 }; let reused = true, probe = 0, last = '', observations;
    const bits = n => n.toString(2).padStart(2, '0');
    const pair = n => `(${bits(n >> 2)},${bits(n & 3)})`;
    const gcd = (a, b) => b === 0 ? a : gcd(b, a % b);
    const fraction = (n, d) => { if (n === 0) return '0'; const g = gcd(n, d); return d === g ? String(n / g) : `${n / g}/${d / g}`; };
    const experiment = shared => {
      const joint = Array.from({ length: 16 }, () => Array(16).fill(0)); let total = 0;
      for (let m = 0; m < 16; m++) for (let k1 = 0; k1 < 4; k1++) {
        const keys = shared ? [k1] : [0, 1, 2, 3];
        for (const k2 of keys) { const c = (((m >> 2) ^ k1) << 2) | ((m & 3) ^ k2); joint[m][c]++; total++; }
      }
      return { joint, total };
    };
    const shared = experiment(true), independent = experiment(false);
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'display:grid;gap:.7rem;min-width:0');
    const observation = make('div', scene, '', 'font-size:1.2rem;font-weight:600;overflow-wrap:anywhere');
    const law = make('div', scene, '', 'font-variant-numeric:tabular-nums');
    make('div', scene, 'Posterior P(M₁=m₁,M₂=m₂ | observed c₁,c₂). Rows: m₁; columns: m₂. Click a cell to inspect its joint entry.');
    const grid = make('div', scene, undefined, 'display:grid;grid-template-columns:2.5rem repeat(4,minmax(0,1fr));gap:.35rem;min-width:0');
    make('div', grid, 'm₁/m₂', 'font-size:.85rem;align-self:center');
    for (let m2 = 0; m2 < 4; m2++) make('div', grid, bits(m2), 'text-align:center;font-weight:600;align-self:center');
    const cells = [];
    for (let m1 = 0; m1 < 4; m1++) {
      make('div', grid, bits(m1), 'font-weight:600;align-self:center');
      for (let m2 = 0; m2 < 4; m2++) {
        const m = 4 * m1 + m2;
        const cell = make('button', grid, '', 'font:inherit;color:var(--ink);border:2px dashed var(--rule);border-radius:4px;padding:.6rem .05rem;min-height:3.4rem;min-width:0');
        cell.type = 'button'; cell.dataset.plaintextPair = String(m);
        ctx.listen(cell, 'click', () => { playback.pause(); probe = m; update(); }); cells.push(cell);
      }
    }
    make('div', scene, 'Solid blue cells have positive posterior mass; dashed cells have zero. A double green border marks the selected probe.', 'font-size:.9rem;color:var(--muted)');
    const entry = make('div', scene, '', 'padding:.6rem;border:1px solid var(--rule);border-radius:4px;background:var(--card);font-variant-numeric:tabular-nums;overflow-wrap:anywhere');
    const relation = make('div', scene, '', 'overflow-wrap:anywhere');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const update = () => {
      const c = Math.max(0, Math.min(15, Math.floor(state.observation + 1e-6)));
      const key = `${c},${reused},${probe}`; if (key === last) return; last = key;
      const { joint, total } = reused ? shared : independent;
      const counts = joint.map(row => row[c]), cipherCount = counts.reduce((a, b) => a + b, 0);
      const messageCount = joint[probe].reduce((a, b) => a + b, 0), jointCount = joint[probe][c];
      const posterior = counts.map(n => fraction(n, cipherCount));
      scene.dataset.keyReuseState = JSON.stringify({ observation: c, reused, probe, total, counts, cipherCount, messageCount, jointCount, posterior });
      observation.textContent = `Observed (c₁,c₂)=${pair(c)}; ${reused ? 'one reused uniform key' : 'two independent uniform keys'}.`;
      law.textContent = `${total} equally likely (message pair, key${reused ? '' : ' pair'}) outcomes; ${cipherCount} produce this observation. P(C=c)=${fraction(cipherCount, total)} in either mode.`;
      cells.forEach((cell, m) => {
        cell.textContent = posterior[m]; cell.setAttribute('aria-label', `Plaintext pair ${pair(m)}, posterior ${posterior[m]}`); cell.setAttribute('aria-pressed', String(m === probe));
        cell.style.borderColor = m === probe ? ctx.colours.green : counts[m] ? ctx.colours.blue : 'var(--rule)';
        cell.style.borderStyle = m === probe ? 'double' : counts[m] ? 'solid' : 'dashed';
        cell.style.borderWidth = m === probe ? '4px' : '2px';
        cell.style.background = counts[m] ? 'var(--panel)' : 'var(--card)';
      });
      entry.textContent = `Probe M=${pair(probe)}: prior P(M=m)=${fraction(messageCount, total)}; joint P(M=m,C=c)=${fraction(jointCount, total)}. Marginal product=${fraction(messageCount * cipherCount, total * total)}. Posterior=${posterior[probe]}.`;
      const xor = (c >> 2) ^ (c & 3);
      relation.textContent = reused ? `c₁⊕c₂=${bits(xor)}. Exactly the four message pairs with m₁⊕m₂=${bits(xor)} remain possible: the repeated key cancels.`
        : 'The two independent uniform masks impose no relation on the plaintext pair after this observation. Their 16 key pairs include the four equal-key pairs.';
      const summary = reused ? `Reused key: four posterior cells are 1/4 and twelve are zero, although the ciphertext-pair marginal is uniform. ${jointCount === 0 ? 'The selected joint entry is zero while both marginals are positive.' : 'The selected posterior differs from the prior 1/16.'}`
        : 'Fresh independent keys: every posterior cell is 1/16, equal to the prior. The joint entries factor into the message and ciphertext marginals in this finite experiment.';
      if (readout.textContent !== summary) readout.textContent = summary;
      if (observations) observations.value = String(c);
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { observation: [0, 15], duration: 15000 });
    const playback = ctx.playback(timeline, { steps: 15 });
    const controls = ctx.root.querySelector('.figure-controls');
    const choices = make('div', controls, undefined, 'display:flex;flex-wrap:wrap;align-items:center;gap:.6rem;margin-top:.6rem');
    const select = title => {
      const label = make('label', choices, `${title}: `);
      return make('select', label, undefined, 'font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem;max-width:100%');
    };
    const mode = select('Key law');
    for (const [value, text] of [['reused', 'One reused uniform key'], ['fresh', 'Two independent uniform keys']]) { const option = make('option', mode, text); option.value = value; }
    ctx.listen(mode, 'change', () => { playback.pause(); reused = mode.value === 'reused'; update(); });
    observations = select('Observed (c₁,c₂)');
    for (let c = 0; c < 16; c++) { const option = make('option', observations, pair(c)); option.value = String(c); }
    ctx.listen(observations, 'change', () => { playback.pause(); timeline.seek(Number(observations.value) * 1000); update(); playback.sync(); });
    const next = make('button', choices, 'Next observation'); next.type = 'button';
    ctx.listen(next, 'click', () => { playback.pause(); timeline.seek(Math.min(15000, (Math.floor(state.observation + 1e-6) + 1) * 1000)); update(); playback.sync(); });
    const witness = make('button', choices, 'Show zero joint entry'); witness.type = 'button';
    ctx.listen(witness, 'click', () => { playback.pause(); reused = true; mode.value = 'reused'; probe = 0; timeline.seek(2000); update(); playback.sync(); });
    ctx.text('The plaintext pair is uniform on all 16 ordered pairs of two-bit words. The key law is independent of that pair. In reused mode one uniform two-bit key masks both messages; all 16×4=64 elementary outcomes are enumerated. In fresh mode two independent uniform keys mask the coordinates, giving 16×16=256 outcomes, including coincident key values. No randomness is sampled.');
    ctx.text('Both experiments have the same uniform ciphertext-pair marginal: each observed pair has probability 1/16. That fact alone does not establish perfect secrecy. Under reuse, cancellation exposes m₁⊕m₂=c₁⊕c₂ and changes the posterior from 1/16 on all pairs to 1/4 on four compatible pairs. With independent fresh keys every posterior stays 1/16. Every count and displayed fraction is exact.');
    ctx.text('Show zero joint entry selects M=(00,00) and C=(00,10), the two-bit instance of reused_key_not_perfectly_secret. Their joint probability is zero while both marginals are 1/16, so their product is the positive number 1/256. Ciphertext relations alone do not identify both unknown messages. These finite information-theoretic distributions illustrate the checked counterexample; no computational-security assumption or claim is involved.');
    ctx.text('Play moves through all 16 observations; Next observation and the observation menu provide exact manual selection. Click or keyboard-activate a posterior cell to choose the probe. Reset returns to observation (00,00), preserving mode and probe. Reduced motion advances one observation at a time.');
    ctx.root.prepend(controls, readout, scene); update(); return { dispose() {} };
  }
});
