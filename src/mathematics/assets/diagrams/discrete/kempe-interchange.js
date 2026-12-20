/* A finite undirected Kempe interchange with a computed component.
   Palette-token motion is illustrative; graph recolouring is atomic. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const vertices = ['r', 'u', 'v', 'z', 'p', 'q'];
    const edges = [['r', 'u'], ['u', 'v'], ['u', 'z'], ['v', 'z'], ['z', 'p'], ['p', 'q']];
    const original = { r: 'a', u: 'b', v: 'a', z: 'c', p: 'a', q: 'b' };
    const palette = ['a', 'b', 'c'], pair = ['a', 'b'];
    const adjacent = vertex => edges.flatMap(([u, v]) => u === vertex ? [v] : v === vertex ? [u] : []);
    const selected = new Set(['r']), pending = ['r'];
    while (pending.length) {
      for (const vertex of adjacent(pending.shift())) {
        if (pair.includes(original[vertex]) && !selected.has(vertex)) {
          selected.add(vertex); pending.push(vertex);
        }
      }
    }
    const exchange = colour => colour === 'a' ? 'b' : colour === 'b' ? 'a' : colour;
    const final = Object.fromEntries(vertices.map(v => [v, selected.has(v) ? exchange(original[v]) : original[v]]));
    const proper = colouring => vertices.every(v => palette.includes(colouring[v])) && edges.every(([u, v]) => colouring[u] !== colouring[v]);
    const category = ([u, v]) => selected.has(u) && selected.has(v) ? 'internal' : selected.has(u) || selected.has(v) ? 'boundary' : 'outside';
    const counts = Object.fromEntries(['internal', 'boundary', 'outside'].map(name => [name, edges.filter(edge => category(edge) === name).length]));
    if (!proper(original) || !proper(final) || selected.size !== 3 || !selected.has('u') || !selected.has('v') ||
        ['z', 'p', 'q'].some(v => selected.has(v) || final[v] !== original[v])) throw new Error('Invalid finite Kempe illustration');
    const component = vertices.filter(v => selected.has(v)).join(', ');
    const coordinates = { r: [60, 80], u: [150, 80], v: [150, 190], z: [260, 135], p: [355, 80], q: [355, 190] };
    const colours = { a: ctx.colours.blue, b: ctx.colours.red, c: ctx.colours.green };
    const ns = 'http://www.w3.org/2000/svg';
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 380'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:31rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const instructions = ctx.text('Colours are named a, b and c as well as drawn in the shared palette. Dashed outer rings mark the selected component. Play inspects six observations; Previous/Next observation, the named buttons and the progress control support manual stepping. The graph changes only in the final observation.');
    const caveat = ctx.text('Moving palette tokens illustrate the exchange a ↔ b, not intermediate graph colourings. The finite example computes its component and checks both endpoint colourings in JavaScript; it is not kernel evaluation. The constructive theorem takes a supplied Boolean component test. This recolouring step does not establish the four-colour theorem or require planarity.');
    const observations = [
      ['A proper colouring', 'Each actual undirected edge has differently named colours at its endpoints. The palette is {a,b,c}.'],
      ['Inspect the a/b induced edges', 'Only r–u, u–v and p–q have both endpoint colours in {a,b}. Dashed edges still belong to the graph, but not to this induced subgraph.'],
      ['Select the component at r', `Finite paths in the induced subgraph reach exactly {${component}}. The separate a/b component {p,q} stays outside. The vertex z has colour c and blocks a/b paths between them.`],
      ['Inspect the component boundary', 'The boundary edges are u–z and v–z. Their outside endpoint z has colour c. An edge with both endpoint colours in {a,b} could not leave the selected component.'],
      ['Exchange the named palette tokens', 'The tokens move outside the graph to illustrate a ↔ b. Every graph vertex still has its original colour throughout this observation; no partial recolouring is presented as a proper colouring.'],
      ['Apply one atomic interchange', `Swap a and b simultaneously on {${component}}. Internal edges swap both endpoints; boundary edges still meet c; outside edges are unchanged. The root r changes from a to b.`]
    ];
    const actions = make('div', ctx.root, undefined, 'figure-playback');
    actions.setAttribute('role', 'group'); actions.setAttribute('aria-label', 'Inspect the Kempe interchange');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose a Kempe observation');
    const state = { position: 0 }, interval = 1800;
    let current = -1, timeline, playback, tokens = [];
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(5, index)) * interval);
      render(); playback.sync();
    };
    const button = (parent, text, action) => {
      const node = make('button', parent, text, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(actions, 'Previous observation', () => seek(current - 1));
    const next = button(actions, 'Next observation', () => seek(current + 1));
    const buttons = ['Original', 'Induced edges', 'Component', 'Boundary', 'Palette exchange', 'Atomic swap']
      .map((text, index) => button(choices, text, () => seek(index)));
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    function plot(index) {
      svg.replaceChildren(); tokens = [];
      const colouring = index === 5 ? final : original;
      for (const edge of edges) {
        const [u, v] = edge, [x, y] = coordinates[u], [a, b] = coordinates[v];
        const induced = pair.includes(original[u]) && pair.includes(original[v]);
        const highlighted = index === 1 && induced || index === 2 && category(edge) === 'internal' ||
          index === 3 && category(edge) === 'boundary';
        draw('path', { d: `M${x} ${y} L${a} ${b}`, fill: 'none', stroke: highlighted ? ctx.colours.ink : ctx.colours.muted,
          'stroke-width': highlighted ? 3.5 : 1.5, 'stroke-dasharray': index === 1 && !induced ? '5 4' : 'none' });
      }
      for (const v of vertices) {
        const [x, y] = coordinates[v];
        if (index >= 2 && selected.has(v)) draw('circle', { cx: x, cy: y, r: 28, fill: 'none', stroke: ctx.colours.ink, 'stroke-width': 1.7, 'stroke-dasharray': '4 3' });
        draw('circle', { cx: x, cy: y, r: 21, fill: ctx.colours.background, stroke: colours[colouring[v]], 'stroke-width': 3 });
        draw('text', { x, y: y + 6, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 17 }, `${v}:${colouring[v]}`);
      }
      draw('text', { x: 220, y: 243, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 16 }, index === 4 ? 'Palette tokens only; graph unchanged' : index === 5 ? 'Complete component swapped atomically' : 'Undirected edges; named vertex colours');
      if (index === 4 || index === 5) {
        draw('path', { d: 'M140 310 Q220 240 300 310 M300 310 Q220 380 140 310', fill: 'none', stroke: ctx.colours.muted, 'stroke-width': 1.3 });
        for (const colour of pair) {
          const circle = draw('circle', { r: 16, fill: ctx.colours.background, stroke: colours[colour], 'stroke-width': 3, 'aria-hidden': 'true' });
          const label = draw('text', { 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 18, 'aria-hidden': 'true' }, colour);
          tokens.push({ circle, label });
        }
      }
      svg.setAttribute('aria-label', `Undirected graph edges r–u, u–v, u–z, v–z, z–p, p–q. Colours: ${vertices.map(v => `${v}=${colouring[v]}`).join(', ')}. ${index >= 2 ? `Selected component: ${component}.` : ''} Proper colouring: ${proper(colouring)}.`);
    }
    function render() {
      const index = Math.min(5, Math.floor(state.position + 1e-7));
      if (index !== current) {
        current = index; const colouring = index === 5 ? final : original;
        heading.textContent = observations[index][0];
        readout.textContent = `Proper colouring: ${proper(colouring)}. ${index >= 2 ? `Selected: {${component}}. Edges: ${counts.internal} internal, ${counts.boundary} boundary, ${counts.outside} outside. z=${colouring.z}, p=${colouring.p}, q=${colouring.q} remain unchanged.` : 'No recolouring has been applied.'}`;
        status.textContent = `Observation ${index + 1} of 6. ${observations[index][1]}`;
        previous.disabled = index === 0; next.disabled = index === 5;
        buttons.forEach((node, i) => node.setAttribute('aria-pressed', String(index === i)));
        plot(index);
      }
      if (tokens.length) {
        const fraction = index === 5 ? 1 : Math.max(0, Math.min(1, state.position - index));
        tokens.forEach(({ circle, label }, i) => {
          const x = i === 0 ? 140 + 160 * fraction : 300 - 160 * fraction;
          const y = 310 + (i === 0 ? -1 : 1) * 140 * fraction * (1 - fraction);
          circle.setAttribute('cx', x); circle.setAttribute('cy', y);
          label.setAttribute('x', x); label.setAttribute('y', y + 6);
        });
      }
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, 5], duration: 5 * interval });
    playback = ctx.playback(timeline, { steps: 5 });
    ctx.root.append(actions, choices, ctx.root.querySelector('.figure-controls'), readout, status, instructions, caveat);
    render();
    return { dispose() {} };
  }
});
