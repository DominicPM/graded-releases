/* A finite relation illustrates predecessor closure, with explicit path witnesses. */
GradedDiagrams.define(document.currentScript, {
  libraries: [],
  mount(ctx) {
    const names = ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H'];
    const edges = [[0, 2], [1, 3], [2, 4], [2, 3], [3, 5], [4, 6], [5, 6]];
    let target = 6, inspected = 0, layer = 0, note = '';
    const layers = seed => {
      const states = [seed.slice().sort((a, b) => a - b)];
      for (;;) {
        const previous = states[states.length - 1];
        const next = names.map((_, i) => i).filter(i => previous.includes(i)
          || edges.some(([a, b]) => a === i && previous.includes(b)));
        if (next.length === previous.length) return states;
        states.push(next);
      }
    };
    const pathFrom = start => {
      const queue = [[start]], seen = new Set([start]);
      for (let at = 0; at < queue.length; at++) {
        const path = queue[at], last = path[path.length - 1];
        if (last === target) return path;
        for (const [a, b] of edges) if (a === last && !seen.has(b)) {
          seen.add(b); queue.push([...path, b]);
        }
      }
      return null;
    };
    const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    svg.style.cssText = 'display:block;width:100%;height:auto;font-family:var(--serif);font-size:18px';
    svg.setAttribute('role', 'img'); svg.setAttribute('aria-label', 'A finite directed relation. Arrows are forward steps; the text below names every predecessor layer and the inspected path.');
    ctx.root.appendChild(svg);
    const legend = ctx.text('Arrows are forward R-steps. Double blue circles mark the original target Q; green circles are added predecessors. The red ring selects a state, and red arrows show a finite path to Q when one exists. State indices 0–7 mean A–H. H is isolated.');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const witness = ctx.text(''); witness.classList.add('figure-readout');
    witness.setAttribute('role', 'status'); witness.setAttribute('aria-live', 'polite'); witness.setAttribute('aria-atomic', 'true');
    const targetSlider = ctx.slider('Target state index', 0, 7, 1, target, n => { target = n; layer = 0; note = ''; render(); });
    const inspectSlider = ctx.slider('Inspect state index', 0, 7, 1, inspected, n => { inspected = n; render(); });
    const controls = document.createElement('div'); controls.className = 'figure-playback';
    controls.setAttribute('role', 'group'); controls.setAttribute('aria-label', 'Predecessor closure controls');
    targetSlider.input.closest('.figure-controls').appendChild(controls);
    const button = (label, action, name) => {
      const element = document.createElement('button'); element.type = 'button'; element.className = 'button';
      element.textContent = label; element.dataset.action = name; controls.appendChild(element); ctx.listen(element, 'click', action); return element;
    };
    const step = button('Add predecessor layer', () => {
      const states = layers([target]);
      if (layer + 1 < states.length) { layer++; note = ''; }
      else note = 'Another predecessor step adds no states: the displayed set is closed.';
      render();
    }, 'step');
    button('Close targets', () => { layer = layers([target]).length - 1; note = ''; render(); }, 'close');
    button('Test closure twice', () => {
      const states = layers([target]), once = states[states.length - 1], second = layers(once);
      layer = states.length - 1;
      note = second.length === 1 ? 'Closing the result adds nothing: C(C(Q)) = C(Q).' : 'The closure test failed.';
      render();
    }, 'twice');
    button('Reset layers', () => { layer = 0; note = ''; render(); }, 'reset');
    const explanation = ctx.text('Add predecessor layers to move backwards from Q. Close targets gathers every state with a finite path to Q; inspect a state to see an actual witness, including the zero-step path at the target. Test closure twice demonstrates idempotence. This exhaustive finite graph is an illustration, not a kernel evaluation or a finite-state assumption of the general theorems.');
    // Keep each action next to its visual result; prose follows the live readouts.
    ctx.root.insertBefore(targetSlider.input.closest('.figure-controls'), svg.nextSibling);
    ctx.root.append(status, witness, legend, explanation);
    function node(tag, attributes, text) {
      const element = document.createElementNS('http://www.w3.org/2000/svg', tag);
      for (const [key, value] of Object.entries(attributes)) element.setAttribute(key, value);
      if (text !== undefined) element.textContent = text;
      svg.appendChild(element); return element;
    }
    let compact;
    function render() {
      const states = layers([target]); layer = Math.min(layer, states.length - 1);
      const current = states[layer], next = states[Math.min(layer + 1, states.length - 1)].filter(n => !current.includes(n));
      const path = pathFrom(inspected), { ink, muted, blue, red, green, background } = ctx.colours;
      const set = values => '{' + values.map(n => names[n]).join(', ') + '}';
      const summary = `Targets Q = {${names[target]}}. Layer ${layer}: ${set(current)}. ${next.length ? `The next layer adds ${set(next)}.` : 'The displayed set is predecessor-closed.'} ${note}`.trim();
      if (status.textContent !== summary) status.textContent = summary;
      const description = path
        ? `Inspect ${names[inspected]}: ${path.length === 1 ? 'the zero-step path' : path.map(n => names[n]).join(' → ')} witnesses membership in C(Q). ${path.length - 1} R-steps. ${current.includes(inspected) ? 'This state is in the displayed layer.' : 'This state has not entered the displayed layer yet.'}`
        : `Inspect ${names[inspected]}: no path reaches ${names[target]} in this finite graph, so this state is outside C(Q).`;
      if (witness.textContent !== description) witness.textContent = description;
      step.textContent = next.length ? 'Add predecessor layer' : 'Check predecessor closure';
      targetSlider.set(target); inspectSlider.set(inspected);
      compact = ctx.root.clientWidth < 500;
      const width = compact ? 360 : 640, xs = compact ? [35, 130, 225, 320] : [65, 235, 405, 575];
      const positions = names.map((_, i) => [xs[Math.floor(i / 2)], i % 2 ? 215 : 75]);
      svg.setAttribute('viewBox', `0 0 ${width} 275`); svg.replaceChildren();
      node('text', { x: 18, y: 25, fill: muted, 'font-size': 16 }, 'Arrows: forward R-steps');
      for (const [a, b] of edges) {
        const [x, y] = positions[a], [tx, ty] = positions[b], length = Math.hypot(tx - x, ty - y);
        const dx = (tx - x) / length, dy = (ty - y) / length;
        const selected = path?.some((n, i) => n === a && path[i + 1] === b), colour = selected ? red : muted;
        const endX = tx - 25 * dx, endY = ty - 25 * dy;
        node('line', { x1: x + 25 * dx, y1: y + 25 * dy, x2: endX, y2: endY, stroke: colour, 'stroke-width': selected ? 3 : 1.5 });
        node('polygon', { points: `${endX},${endY} ${endX - 9 * dx + 4 * dy},${endY - 9 * dy - 4 * dx} ${endX - 9 * dx - 4 * dy},${endY - 9 * dy + 4 * dx}`, fill: colour });
      }
      positions.forEach(([x, y], i) => {
        const colour = i === target ? blue : current.includes(i) ? green : muted;
        node('circle', { cx: x, cy: y, r: 17, stroke: colour, 'stroke-width': 2,
          fill: current.includes(i) ? `color-mix(in srgb, ${colour} 18%, ${background})` : background });
        if (i === target) node('circle', { cx: x, cy: y, r: 13, stroke: blue, 'stroke-width': 1, fill: 'none' });
        if (i === inspected) node('circle', { cx: x, cy: y, r: 22, stroke: red, 'stroke-width': 2, fill: 'none' });
        node('text', { x, y: y + 6, fill: ink, 'text-anchor': 'middle' }, names[i]);
      });
      node('text', { x: xs[3], y: 254, fill: muted, 'text-anchor': 'middle', 'font-size': 16 }, 'H isolated');
    }
    render();
    if (typeof ResizeObserver !== 'undefined') {
      let pending = 0;
      const resize = new ResizeObserver(() => {
        if (!pending && compact !== (ctx.root.clientWidth < 500)) pending = requestAnimationFrame(() => { pending = 0; render(); });
      });
      resize.observe(ctx.root); ctx.onCleanup(() => { resize.disconnect(); cancelAnimationFrame(pending); });
    }
    return { dispose() {} };
  }
});
