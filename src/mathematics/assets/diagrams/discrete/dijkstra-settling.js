/* Exact integer instance of dijkstra_settle: occurrence extraction, prefix emission, then key filtering. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const vertices = ['s', 'c', 'a', 'b', 't'];
    const positions = [[-3.7, 0], [-1.5, 0], [.4, 1.6], [.4, -1.6], [2.4, 0]];
    const edges = [
      { id: 'ta', a: 't', b: 'a', cost: 2 }, { id: 'tb', a: 't', b: 'b', cost: 5 },
      { id: 'ab', a: 'a', b: 'b', cost: 1 }, { id: 'ac', a: 'a', b: 'c', cost: 4 },
      { id: 'bc', a: 'b', b: 'c', cost: 1 }, { id: 'cs', a: 'c', b: 's', cost: 3 },
      { id: 'as', a: 'a', b: 's', cost: 10 }
    ];
    const states = [{ pending: [{ vertex: 't', cost: 0, path: [] }], settled: [], selected: null, removed: [] }];
    // extract_minimum keeps the earliest minimum occurrence and every other occurrence in order.
    while (states.at(-1).pending.length) {
      const old = states.at(-1);
      let chosen = 0;
      for (let i = 1; i < old.pending.length; i++) if (old.pending[i].cost < old.pending[chosen].cost) chosen = i;
      const selected = old.pending[chosen], remaining = old.pending.filter((_, i) => i !== chosen);
      const settled = [selected, ...old.settled];
      const emitted = edges.flatMap(edge => {
        const vertex = edge.a === selected.vertex ? edge.b : edge.b === selected.vertex ? edge.a : null;
        return vertex === null ? [] : [{ vertex, cost: edge.cost + selected.cost, path: [edge.id, ...selected.path] }];
      });
      const reached = new Set(settled.map(row => row.vertex));
      const combined = [...remaining, ...emitted];
      states.push({ pending: combined.filter(row => !reached.has(row.vertex)), settled, selected,
        removed: combined.filter(row => reached.has(row.vertex)) });
    }
    const state = { position: 0 };
    let stage = 0, inspection = 'p:0', lastStage = -1;
    const current = () => states[stage];
    const record = () => {
      const [kind, index] = inspection.split(':');
      return (kind === 'p' ? current().pending : kind === 's' ? current().settled : current().removed)[Number(index)];
    };
    const settled = vertex => current().settled.some(row => row.vertex === vertex);
    const board = ctx.createBoard({ boundingbox: [-4.45, 2.5, 3.15, -2.5], keepaspectratio: true,
      pan: { enabled: false }, zoom: { enabled: false } });
    const points = vertices.map((vertex, i) => board.create('point', positions[i], {
      name: vertex, fixed: true, highlight: false, transitionDuration: 0,
      strokeColor: ctx.colours.ink,
      fillColor: () => settled(vertex) ? ctx.colours.green : current().pending.some(row => row.vertex === vertex) ? ctx.colours.blue : ctx.colours.background,
      size: () => current().selected?.vertex === vertex ? 7 : 4,
      label: { offset: [0, 17], fontSize: 17, cssStyle: 'font-family:var(--serif);color:var(--ink)' }
    }));
    const offsets = [[.1, .2], [.1, -.22], [.2, .1], [-.16, .16], [-.12, -.23], [0, -.25], [-.25, .25]];
    edges.forEach((edge, i) => {
      const a = vertices.indexOf(edge.a), b = vertices.indexOf(edge.b);
      board.create('segment', [points[a], points[b]], {
        fixed: true, highlight: false, transitionDuration: 0,
        strokeColor: () => record()?.path.includes(edge.id) ? ctx.colours.red : ctx.colours.muted,
        strokeWidth: () => record()?.path.includes(edge.id) ? 4 : 1.5,
        dash: () => settled(edge.a) !== settled(edge.b) ? 2 : 0
      });
      board.create('text', [(positions[a][0] + positions[b][0]) / 2 + offsets[i][0],
        (positions[a][1] + positions[b][1]) / 2 + offsets[i][1], `${edge.id}: ${edge.cost}`], {
        fixed: true, highlight: false, anchorX: 'middle', fontSize: 15,
        cssStyle: 'font-family:var(--serif);color:var(--ink)'
      });
    });
    const graph = board.containerObj;
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const witness = ctx.text(''); witness.classList.add('figure-readout');
    const lists = make('div', ctx.root, undefined, 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,230px),1fr));gap:.8rem;padding:.7rem;min-width:0');
    const list = title => {
      const section = make('section', lists); make('div', section, title, 'font-weight:600');
      const rows = make('ol', section, undefined, 'padding-left:1.5rem;margin:.5rem 0;overflow-wrap:anywhere');
      return rows;
    };
    const pending = list('Pending: actual occurrence order'), known = list('Settled: newest first');
    const render = (element, rows) => {
      element.replaceChildren();
      if (!rows.length) make('li', element, 'Empty', 'list-style:none');
      rows.forEach(row => {
        const item = make('li', element, `${row.vertex}: ${row.cost}; [${row.path.join(', ')}]`);
        item.dataset.vertex = row.vertex; item.dataset.cost = String(row.cost); item.dataset.edges = row.path.join(',');
      });
    };
    pending.dataset.records = 'pending'; known.dataset.records = 'settled';
    let select;
    const routeText = row => {
      let vertex = row.vertex; const route = [vertex];
      for (const id of row.path) {
        const edge = edges.find(candidate => candidate.id === id);
        vertex = edge.a === vertex ? edge.b : edge.a; route.push(vertex);
      }
      return route.join(' → ');
    };
    const update = () => {
      stage = Math.max(0, Math.min(states.length - 1, Math.floor(state.position + 1e-6)));
      const changed = stage !== lastStage;
      if (changed) {
        lastStage = stage; ctx.root.dataset.settlingStage = String(stage);
        inspection = current().pending.length ? 'p:0' : 's:0';
        render(pending, current().pending); render(known, current().settled);
        if (select) {
          select.replaceChildren();
          for (const [kind, rows] of [['p', current().pending], ['s', current().settled], ['r', current().removed]]) rows.forEach((row, i) => {
            const option = make('option', select, `${kind === 'p' ? 'Pending' : kind === 's' ? 'Settled' : 'Filtered'} ${i + 1}: ${row.vertex}, cost ${row.cost}`); option.value = `${kind}:${i}`;
          });
          select.value = inspection;
        }
      }
      const removed = current().removed.map(row => `${row.vertex}:${row.cost}`).join(', ');
      const summary = `Settling step ${stage}/5. ${current().selected ? `Selected ${current().selected.vertex} at cost ${current().selected.cost}.` : 'Initial pending record: target t with cost 0 and empty walk.'} Removed settled-key occurrences: [${removed}]. ${stage === 5 ? 'This graph is exhausted; all five vertices are settled.' : 'Parallel pending routes remain separate until their vertex is settled.'}`;
      if (readout.textContent !== summary) readout.textContent = summary;
      const row = record();
      const description = `Inspected ${inspection.startsWith('p') ? 'pending' : inspection.startsWith('s') ? 'settled' : 'filtered'} record: ${routeText(row)}; edge list [${row.path.join(', ')}]; exact cost ${row.cost}. ${inspection.startsWith('p') ? 'This is a valid route; its label is not yet certified minimum.' : inspection.startsWith('s') ? 'The settled label is minimum for this vertex.' : 'Its key is already settled: this valid route is removed, and its cost need not be minimum.'}`;
      if (witness.textContent !== description) witness.textContent = description;
      if (changed) board.update();
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { position: [0, 5], duration: 10000 });
    const playback = ctx.playback(timeline, { steps: 5 });
    const controls = ctx.root.querySelector('.figure-controls');
    const actions = make('div', controls, undefined, 'display:flex;flex-wrap:wrap;align-items:center;gap:.6rem;margin-top:.6rem');
    const step = make('button', actions, 'Settle one vertex'); step.type = 'button';
    ctx.listen(step, 'click', () => { playback.pause(); timeline.seek(Math.min(10000, (stage + 1) * 2000)); update(); playback.sync(); });
    const label = make('label', actions, 'Inspect an actual record: ');
    select = make('select', label, undefined, 'font:inherit;max-width:100%;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem');
    ctx.listen(select, 'change', () => { playback.pause(); inspection = select.value; update(); board.update(); });
    ctx.text('All edges are undirected. Edge labels give identity and nonnegative integer weight; proposal order is ta, tb, ab, ac, bc, cs, as. Solid green points are settled, blue points have pending records, hollow points are undiscovered; the largest point was just settled. Dashed edges cross the settled cut. Red thick edges show the inspected record, read from its vertex towards target t; the textual witness gives that direction explicitly.');
    ctx.text('Each step extracts the earliest minimum occurrence, prepends it to settled, appends incident-edge prefixes in proposal order, then removes every occurrence whose key is now settled. Pending is never deduplicated or sorted: b:5 remains beside b:3 until b settles. The displayed edge lists are the actual records, including repeated edges in removed backtracking candidates.');
    ctx.text('Use Play, Settle one vertex, or seek/reset. This exact finite JavaScript model follows dijkstra_settle and illustrates dijkstra_label_state_advance; it is not kernel evaluation or a proof of the general theorem. Nonnegative weights and reflected total cost comparison justify minimum labels. The general finite-step completion bound is a separate result.');
    graph.after(controls); controls.after(readout); readout.after(witness); witness.after(lists);
    update(); return { dispose() {} };
  }
});
