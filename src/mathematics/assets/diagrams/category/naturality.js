/* The walking-arrow source has one non-identity arrow. Enumerate its 16 typed
   component families, and compare both composite functions on both inputs. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    const maps = [[0, 0], [0, 1], [1, 0], [1, 1]];
    const names = ['Constant 0', 'Identity', 'Swap', 'Constant 1'];
    const state = { a: 1, b: 1, x: 0, phase: 0 };
    let playback, timeline, disposed = false, compactRendered;
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('role', 'img');
    svg.setAttribute('aria-label', 'The two routes of a naturality square, expanded into function applications. Every intermediate and final value is also listed below.');
    svg.style.cssText = 'display:block;width:100%;height:auto;font-family:var(--serif);font-size:18px';
    ctx.root.appendChild(svg);
    const model = ctx.text('The source has two objects a, b and one non-identity arrow f: a → b. All four image sets are {0, 1}. F(f) swaps 0 and 1; G(f) is the identity. Naturality must hold for both inputs, not just the currently traced one.');
    const components = ctx.text('');
    const status = ctx.text(''); status.classList.add('figure-readout'); status.setAttribute('aria-live', 'polite');
    const comparisons = ctx.text('');
    const trace = ctx.text('');
    const input = ctx.slider('Trace input x', 0, 1, 1, state.x, value => { state.x = value; restart(); });
    const controls = input.input.closest('.figure-controls'), parameters = controls.firstChild;
    const choices = [];
    for (const [key, label] of [['a', 'Component at a'], ['b', 'Component at b']]) {
      const group = document.createElement('div');
      group.setAttribute('role', 'group'); group.setAttribute('aria-label', label);
      group.style.cssText = 'display:flex;align-items:center;gap:.4rem;flex-wrap:wrap;margin-bottom:.65rem';
      const heading = document.createElement('span'); heading.textContent = `η${key}:`; group.appendChild(heading);
      names.forEach((name, index) => {
        const button = document.createElement('button'); button.type = 'button'; button.className = 'button';
        button.textContent = name; group.appendChild(button); choices.push({ button, key, index });
        ctx.listen(button, 'click', () => { state[key] = index; restart(); });
      });
      controls.insertBefore(group, parameters);
    }
    const complete = document.createElement('button'); complete.type = 'button'; complete.className = 'button';
    complete.textContent = 'Fill compatible ηb';
    controls.appendChild(complete);
    ctx.listen(complete, 'click', () => {
      const required = [maps[state.a][1], maps[state.a][0]];
      state.b = maps.findIndex(map => map.every((value, index) => value === required[index])); restart();
    });
    ctx.text('Start with identity components: both are bijections, yet the two routes disagree. Fill compatible ηb to obtain a natural isomorphism. Then choose a constant component and fill ηb again: the square commutes, but the components are not invertible.');
    ctx.text('Play traces the two applications; the small markers indicate the current stage of each route. Reset returns to the common input. The finite model has 16 component families, four natural transformations and two natural isomorphisms. These exact JavaScript checks illustrate the linked theorem; they are not kernel-checked proofs.');
    function setText(element, text) { if (element.textContent !== text) element.textContent = text; }
    function node(tag, attrs, text) {
      const element = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) element.setAttribute(key, value);
      if (text !== undefined) element.textContent = text;
      svg.appendChild(element); return element;
    }
    function restart() {
      playback?.pause(); timeline?.seek(0); state.phase = 0; render();
    }
    function render() {
      if (disposed) return;
      const { ink, muted, blue, red, green, background } = ctx.colours;
      const compact = ctx.root.clientWidth < 500; compactRendered = compact;
      const width = compact ? 380 : 700, xs = compact ? [35, 190, 345] : [60, 350, 640];
      svg.setAttribute('viewBox', `0 0 ${width} 340`); svg.replaceChildren();
      const a = maps[state.a], b = maps[state.b], x = state.x;
      const upper = [x, 1 - x, b[1 - x]], lower = [x, a[x], a[x]];
      const tests = [0, 1].map(value => ({ x: value, upper: b[1 - value], lower: a[value] }));
      const natural = tests.every(test => test.upper === test.lower);
      const invertible = a[0] !== a[1] && b[0] !== b[1];
      for (const [row, values, objects, labels, colour, dashed] of [
        [0, upper, ['F(a)', 'F(b)', 'G(b)'], ['F(f) = swap', 'ηb'], blue, false],
        [1, lower, ['F(a)', 'G(a)', 'G(b)'], ['ηa', 'G(f) = id'], red, true]
      ]) {
        const y = 115 + row * 155;
        node('text', { x: width / 2, y: y - 90, fill: colour, 'text-anchor': 'middle' }, row ? 'Lower route: component, then G(f)' : 'Upper route: F(f), then component');
        for (let index = 0; index < 2; index++) {
          node('path', { d: `M ${xs[index] + 26} ${y} L ${xs[index + 1] - 28} ${y}`, stroke: colour,
            'stroke-width': 2, 'stroke-dasharray': dashed ? '7 5' : 'none', fill: 'none' });
          node('path', { d: `M ${xs[index + 1] - 35} ${y - 5} L ${xs[index + 1] - 27} ${y} L ${xs[index + 1] - 35} ${y + 5}`,
            stroke: colour, 'stroke-width': 2, fill: 'none' });
          node('text', { x: (xs[index] + xs[index + 1]) / 2, y: y - 28, fill: ink, 'text-anchor': 'middle' }, labels[index]);
        }
        values.forEach((value, index) => {
          node('text', { x: xs[index], y: y - 50, fill: ink, 'text-anchor': 'middle' }, objects[index]);
          node('circle', { cx: xs[index], cy: y, r: 23, stroke: index === 2 && natural ? green : muted,
            'stroke-width': 2, fill: background });
          node('text', { x: xs[index], y: y + 6, fill: ink, 'text-anchor': 'middle', 'data-value': `${row}-${index}` }, String(value));
        });
        const phase = Math.max(0, Math.min(2, state.phase)), segment = Math.min(1, Math.floor(phase));
        const markerX = xs[segment] + (xs[segment + 1] - xs[segment]) * (phase - segment);
        node('circle', { cx: markerX, cy: y + 36, r: 6, fill: colour, 'data-trace': row ? 'lower' : 'upper' });
      }
      setText(components, `ηa: ${names[state.a]} (0 ↦ ${a[0]}, 1 ↦ ${a[1]}); ηb: ${names[state.b]} (0 ↦ ${b[0]}, 1 ↦ ${b[1]}).`);
      setText(status, `${natural ? 'Naturality: both inputs agree.' : 'Naturality fails: at least one input disagrees.'} ${invertible ? 'Both components are bijective.' : 'At least one component is not bijective.'} ${natural && invertible ? 'This family is a natural isomorphism.' : natural ? 'This is natural, but not a natural isomorphism.' : 'This family is not a natural transformation.'}`);
      setText(comparisons, tests.map(test => `x = ${test.x}: ηb(F(f)(x)) = ${test.upper}; G(f)(ηa(x)) = ${test.lower} ${test.upper === test.lower ? '✓' : '✗'}`).join(' · '));
      const step = Math.min(2, Math.floor(state.phase + 1e-8));
      setText(trace, `Traced input x = ${x}. ${step === 0 ? 'Both routes start at the same input.' : step === 1 ? `After one map: upper value ${upper[1]} in F(b); lower value ${lower[1]} in G(a).` : `After both maps: upper output ${upper[2]}, lower output ${lower[2]} in G(b).`}`);
      input.set(state.x);
      for (const { button, key, index } of choices) {
        const active = state[key] === index; button.setAttribute('aria-pressed', String(active));
        button.style.color = active ? 'var(--accent)' : 'var(--muted)';
        button.style.borderColor = active ? 'var(--accent)' : 'var(--rule)';
        button.style.backgroundColor = active ? 'var(--card)' : 'transparent';
      }
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { phase: [0, 2], duration: 3000 });
    playback = ctx.playback(timeline, { steps: 2 });
    if (typeof ResizeObserver !== 'undefined') {
      let frame;
      const observer = new ResizeObserver(() => {
        if ((ctx.root.clientWidth < 500) !== compactRendered && frame === undefined) {
          frame = requestAnimationFrame(() => { frame = undefined; render(); });
        }
      });
      observer.observe(ctx.root);
      ctx.onCleanup(() => { observer.disconnect(); if (frame !== undefined) cancelAnimationFrame(frame); });
    }
    model.insertAdjacentElement('afterend', controls);
    render();
    return { dispose() { disposed = true; }, setTheme() { render(); } };
  }
});
