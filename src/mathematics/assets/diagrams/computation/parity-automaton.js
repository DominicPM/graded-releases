/* Finite model of run_cons and run_append, not a kernel execution engine. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const state = { position: 0 };
    let word = '10110', split = 2;
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 600 220');
    svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'Two-state parity automaton. Zero preserves the state; one swaps even and odd. Even is accepting.');
    svg.style.cssText = 'display:block;width:100%;max-height:18rem;font-family:var(--serif);color:var(--ink)';
    ctx.root.append(svg);
    const element = (tag, attrs, text) => {
      const el = document.createElementNS(ns, tag);
      Object.entries(attrs).forEach(([k, v]) => el.setAttribute(k, v));
      if (text) el.textContent = text;
      svg.append(el); return el;
    };
    const line = attrs => element('path', { fill: 'none', stroke: 'currentColor', 'stroke-width': 2, ...attrs });
    const label = (x, y, text) => element('text', { x, y, 'text-anchor': 'middle', fill: 'currentColor', 'font-size': 19 }, text);
    line({ d: 'M 52 110 H 119' }); line({ d: 'M 109 104 L 120 110 L 109 116' });
    line({ d: 'M 212 88 Q 300 20 388 88' }); line({ d: 'M 376 84 L 388 88 L 382 77' });
    line({ d: 'M 388 132 Q 300 200 212 132' }); line({ d: 'M 224 136 L 212 132 L 218 143' });
    label(300, 45, '1'); label(300, 192, '1');
    line({ d: 'M 140 70 C 72 4 252 4 190 70' }); line({ d: 'M 189 56 L 190 70 L 203 66' });
    line({ d: 'M 410 70 C 348 4 528 4 460 70' }); line({ d: 'M 459 56 L 460 70 L 473 66' });
    label(165, 20, '0'); label(435, 20, '0');
    const circles = [165, 435].map(cx => element('circle', { cx, cy: 110, r: 47, stroke: 'currentColor', 'stroke-width': 2, fill: 'var(--card)' }));
    element('circle', { cx: 165, cy: 110, r: 40, stroke: 'currentColor', 'stroke-width': 1, fill: 'none' });
    label(165, 117, 'even'); label(435, 117, 'odd');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const append = ctx.text('');
    ctx.text('Read the word from left to right. A 1 changes parity; a 0 preserves it. The double circle marks acceptance. Step consumes exactly one symbol. Change the split to check concatenation: running the suffix begins in the state reached by the prefix.');
    const controls = document.createElement('div');
    controls.style.cssText = 'display:flex;flex-wrap:wrap;gap:.5rem;margin:.75rem 0';
    ctx.root.append(controls);
    const button = (text, fn) => {
      const b = document.createElement('button'); b.type = 'button'; b.textContent = text;
      controls.append(b); ctx.listen(b, 'click', fn); return b;
    };
    const run = (q, xs) => [...xs].reduce((s, a) => s ^ Number(a), q);
    const name = q => q ? 'odd' : 'even';
    const update = () => {
      const n = Math.min(word.length, Math.floor(state.position + 1e-6));
      const q = run(0, word.slice(0, n));
      circles.forEach((c, i) => {
        c.setAttribute('stroke', i === q ? 'var(--constant)' : 'currentColor');
        c.setAttribute('stroke-width', i === q ? '5' : '2');
      });
      svg.setAttribute('aria-label', `Parity automaton: current state ${name(q)} after ${n} of ${word.length} symbols.`);
      readout.textContent = `Word ${word}; consumed ${word.slice(0, n) || 'ε'} | remaining ${word.slice(n) || 'ε'}; current state ${name(q)}${n === word.length ? (q === 0 ? '; accepted.' : '; rejected.') : '; input remains.'}`;
      const xs = word.slice(0, split), ys = word.slice(split), middle = run(0, xs);
      append.textContent = `Split ${xs || 'ε'} · ${ys || 'ε'}: run(even, whole) = ${name(run(0, word))}; run(${name(middle)}, suffix) = ${name(run(middle, ys))}. The intermediate state is ${name(middle)}.`;
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { position: [0, 5], duration: 5000 });
    const playback = ctx.playback(timeline, { steps: 5 });
    button('Step one symbol', () => { playback.pause(); timeline.seek(Math.min(5000, (Math.floor(state.position + 1e-6) + 1) * 1000)); update(); playback.sync(); });
    const splitter = ctx.slider('Concatenation split', 0, 5, 1, split, n => { split = n; update(); });
    ['10110', '11111', '00000'].forEach(example => button(`Read ${example}`, () => {
      playback.pause(); word = example; timeline.seek(0); state.position = 0; splitter.set(split); update(); playback.sync();
    }));
    ctx.text('This finite JavaScript model illustrates the checked run_cons, run_append and accepted_language_member laws; the animation itself is not a machine-checked proof.');
    update(); return { dispose() {} };
  }
});
