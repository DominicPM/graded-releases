/* A finite undirected example of the library's candidate-ordered frontier step. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const vertices = ['s', 'a', 'b', 'c', 'd', 'e', 'z'];
    const positions = [[0, 0], [2, 1], [2, -1], [4, 1], [4, -1], [6, 0], [6, -2]];
    const edges = [[0, 1], [0, 2], [1, 3], [2, 3], [2, 4], [3, 5], [4, 5]];
    const states = [{ visited: [0], frontier: [{ vertex: 0, path: [] }] }];
    // As next_frontier does: scan candidates, then old routes, then edge identities.
    for (let n = 0; n < 4; n++) {
      const previous = states[n], frontier = [];
      for (let vertex = 0; vertex < vertices.length; vertex++) {
        if (previous.visited.includes(vertex)) continue;
        for (const route of previous.frontier) {
          const edge = edges.findIndex(([a, b]) => (a === route.vertex && b === vertex) || (b === route.vertex && a === vertex));
          if (edge < 0) continue;
          frontier.push({ vertex, path: [...route.path, edge] }); break;
        }
      }
      states.push({ visited: [...previous.visited, ...frontier.map(route => route.vertex)], frontier });
    }
    const state = { level: 0, target: 5 };
    const level = () => Math.min(4, Math.max(0, Math.floor(state.level + 1e-7)));
    const routeAt = vertex => {
      for (let n = 0; n <= level(); n++) {
        const route = states[n].frontier.find(route => route.vertex === vertex);
        if (route) return route;
      }
      return null;
    };
    const selected = edge => routeAt(state.target)?.path.includes(edge);
    const board = ctx.createBoard({ boundingbox: [-.8, 2, 7, -2.8], keepaspectratio: true });
    const points = positions.map(([x, y], vertex) => board.create('point', [x, y], {
      name: vertices[vertex], fixed: true, highlight: false, transitionDuration: 0,
      size: () => states[level()].frontier.some(route => route.vertex === vertex) ? 7 : 4,
      strokeColor: ctx.colours.ink,
      fillColor: () => states[level()].frontier.some(route => route.vertex === vertex) ? ctx.colours.green
        : states[level()].visited.includes(vertex) ? ctx.colours.blue : ctx.colours.background,
      label: { offset: [0, 15], cssStyle: 'font-family:var(--serif);color:var(--ink)' }
    }));
    edges.forEach(([a, b], edge) => {
      board.create('segment', [points[a], points[b]], {
        fixed: true, highlight: false, transitionDuration: 0,
        strokeColor: () => selected(edge) ? ctx.colours.red : ctx.colours.muted,
        strokeWidth: () => selected(edge) ? 4 : 1.5
      });
      board.create('text', [(positions[a][0] + positions[b][0]) / 2,
        (positions[a][1] + positions[b][1]) / 2 - .16, `e${edge + 1}`], {
        fixed: true, highlight: false, anchorX: 'middle',
        cssStyle: 'font-family:var(--serif);color:var(--ink)'
      });
    });
    ctx.text('Undirected graph, source s; candidate order s, a, b, c, d, e, z and edge order e1,…,e7. Large green points are the current frontier; small blue points were visited earlier; hollow points are undiscovered. The isolated vertex z stays undiscovered.');
    const readout = ctx.text(''); readout.classList.add('figure-readout'); readout.setAttribute('aria-live', 'polite');
    const witness = ctx.text(''); witness.classList.add('figure-readout');
    let levelSlider, targetSlider;
    const update = () => {
      const n = level(), current = states[n], route = routeAt(state.target);
      const names = items => items.map(vertex => vertices[vertex]).join(', ');
      const summary = `Layer ${n}. Visited: [${names(current.visited)}]. Frontier: [${names(current.frontier.map(entry => entry.vertex))}]. ${n === 4 ? 'The frontier is empty: all reachable vertices have been found.' : `Every stored frontier path has ${n} edges.`}`;
      if (readout.textContent !== summary) readout.textContent = summary;
      const description = route ? `Target ${vertices[state.target]}: stored edge path [${route.path.map(edge => `e${edge + 1}`).join(', ')}], length ${route.path.length}. ${route.path.length ? 'The red edges show this shortest witness.' : 'The empty path stays at the source.'}`
        : `Target ${vertices[state.target]}: no stored path at this layer. ${state.target === 6 ? 'It is isolated, so no layer can reach it.' : 'Advance the layer to discover it.'}`;
      if (witness.textContent !== description) witness.textContent = description;
      levelSlider?.set(n); targetSlider?.set(state.target); board.update();
    };
    levelSlider = ctx.slider('Breadth-first layer', 0, 4, 1, 0, value => { state.level = value; update(); });
    targetSlider = ctx.slider('Target index: 0 s, 1 a, 2 b, 3 c, 4 d, 5 e, 6 z', 0, 6, 1, 5, value => { state.target = value; update(); });
    ctx.text('Freshness explains shortestness: a walk with fewer edges would have discovered this endpoint at an earlier layer. Candidate and route order choose one witness when several shortest walks exist; they do not alter the minimum length. This JavaScript example illustrates the checked general result; it is not a kernel evaluation of Graded.');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { level: [0, 4], duration: 8000 });
    ctx.playback(timeline, { steps: 4 }); update();
    return { dispose() {} };
  }
});
