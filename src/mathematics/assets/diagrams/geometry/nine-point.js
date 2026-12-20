/* Coordinate construction with a visible guard against collinear vertices. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const { ink, blue, red, green, muted } = ctx.colours;
    const board = ctx.createBoard({ boundingbox: [-.8, 3.6, 5.8, -.8], keepaspectratio: true });
    const vertices = [[0, 0], [5, 0], [.8, 2.6]].map((xy, i) => board.create('point', xy,
      { name: ['A', 'B', 'C'][i], size: 3, strokeColor: ink, fillColor: ink }));
    // Anime.js owns interpolation. JSXGraph's default CSS opacity transitions
    // restart on every frame in WebKit and keep moving markers invisible.
    const fixed = { fixed: true, highlight: false, transitionDuration: 0 };
    board.create('polygon', vertices, { ...fixed, fillOpacity: 0, borders: { strokeColor: ink, strokeWidth: 2 }, hasInnerPoints: false });
    const message = ctx.text(''); message.classList.add('figure-readout');
    message.setAttribute('role', 'status'); message.setAttribute('aria-live', 'polite'); message.setAttribute('aria-atomic', 'true');
    ctx.text('Drag A, B or C, or use their coordinate sliders. Black markers are side midpoints. Play moves green markers to altitude feet, then red markers halfway towards H; dashed lines show each construction. The completed positions are the nine points on the circle.');
    const reveal = { phase: 0 };
    const opacity = family => family === 0 ? 1 : Math.max(0, Math.min(1, (reveal.phase - (family - 1) * 1.2) / .8));
    function geometry() {
      const p = vertices.map(v => [v.X(), v.Y()]);
      const [[ax, ay], [bx, by], [cx, cy]] = p;
      const d = 2 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by));
      const scale = Math.max(1, ...p.map(([x, y]) => x * x + y * y));
      if (Math.abs(d) < 1e-7 * scale) return null;
      const aa = ax * ax + ay * ay, bb = bx * bx + by * by, cc = cx * cx + cy * cy;
      const o = [(aa * (by - cy) + bb * (cy - ay) + cc * (ay - by)) / d,
        (aa * (cx - bx) + bb * (ax - cx) + cc * (bx - ax)) / d];
      const h = [ax + bx + cx - 2 * o[0], ay + by + cy - 2 * o[1]];
      const n = o.map((v, i) => (v + h[i]) / 2), points = [];
      for (let i = 0; i < 3; i++) {
        const a = p[i], b = p[(i + 1) % 3], c = p[(i + 2) % 3];
        points.push(b.map((v, j) => (v + c[j]) / 2));
      }
      for (let i = 0; i < 3; i++) {
        const a = p[i], b = p[(i + 1) % 3], c = p[(i + 2) % 3];
        const v = c.map((x, j) => x - b[j]), t = ((a[0] - b[0]) * v[0] + (a[1] - b[1]) * v[1]) / (v[0] ** 2 + v[1] ** 2);
        points.push(b.map((x, j) => x + t * v[j]));
      }
      for (const a of p) points.push(a.map((v, i) => (v + h[i]) / 2));
      return { o, h, n, points, r: Math.hypot(ax - o[0], ay - o[1]) / 2 };
    }
    let current = geometry(), viewNote = '', fittedMode = 'auto';
    const positions = () => vertices.map(point => [point.X(), point.Y()]);
    const bounds = points => {
      const xs = points.map(point => point[0]), ys = points.map(point => point[1]);
      return [Math.min(...xs), Math.max(...ys), Math.max(...xs), Math.min(...ys)];
    };
    const span = box => Math.max(.5, box[2] - box[0], box[1] - box[3]);
    function fitView(mode = 'auto') {
      fittedMode = mode;
      // Fit completed constructions, rather than moving animation markers,
      // so playback cannot make the viewport chase its own interpolation.
      const triangle = positions();
      const local = current ? triangle.concat(current.points.slice(0, 6)) : triangle;
      const close = bounds(local);
      const whole = current ? bounds(local.concat([current.o, current.h, current.n,
        [current.n[0] - current.r, current.n[1] - current.r],
        [current.n[0] + current.r, current.n[1] + current.r]])) : close;
      const distant = current && span(whole) > 8 * span(close);
      const complete = mode === 'full' || (mode === 'auto' && !distant);
      const box = complete ? whole : close, padding = .14 * span(box);
      const aspect = board.containerObj.clientWidth / board.containerObj.clientHeight;
      const width = Math.max(box[2] - box[0] + 2 * padding,
        (box[1] - box[3] + 2 * padding) * aspect);
      const height = width / aspect, x = (box[0] + box[2]) / 2, y = (box[1] + box[3]) / 2;
      board.setBoundingBox([x - width / 2, y + height / 2, x + width / 2, y - height / 2], true);
      viewNote = distant ? (complete
        ? ' Full construction view: distant centres make the nearly flat triangle small. Focus triangle restores local detail.'
        : ' Nearly flat triangle: the circle and centres are distant. The local view preserves triangle detail; Fit full construction includes them.') : '';
    }

    const coord = (kind, i) => () => current ? current[kind][i] : 0;
    for (const [kind, name, colour] of [['o', 'O', muted], ['h', 'H', red], ['n', 'N', blue]]) {
      board.create('point', [coord(kind, 0), coord(kind, 1)], { ...fixed, name, size: 2, strokeColor: colour, fillColor: colour, visible: () => !!current });
    }
    board.create('circle', [[coord('n', 0), coord('n', 1)], () => current ? current.r : 0],
      { ...fixed, strokeColor: blue, strokeWidth: 2, visible: () => !!current });
    function constructionPoint(i, axis) {
      if (!current) return 0;
      const family = Math.floor(i / 3), target = current.points[i][axis];
      if (family === 0) return target;
      const vertex = vertices[i % 3], start = axis === 0 ? vertex.X() : vertex.Y();
      return start + opacity(family) * (target - start);
    }
    for (let i = 0; i < 9; i++) {
      const colour = [ink, green, red][Math.floor(i / 3)];
      board.create('point', [() => constructionPoint(i, 0), () => constructionPoint(i, 1)],
        { ...fixed, name: '', size: 3, strokeColor: colour, fillColor: colour,
          fillOpacity: () => opacity(Math.floor(i / 3)), strokeOpacity: () => opacity(Math.floor(i / 3)),
          visible: () => !!current && opacity(Math.floor(i / 3)) > 0 });
    }
    // Faint guides reveal the constructions rather than merely changing a counter.
    for (let i = 0; i < 3; i++) {
      board.create('segment', [vertices[i], [() => current ? current.points[3 + i][0] : 0, () => current ? current.points[3 + i][1] : 0]],
        { ...fixed, strokeColor: green, dash: 2, strokeWidth: 1.2,
          strokeOpacity: () => .45 * opacity(1), visible: () => !!current && opacity(1) > 0,
          point2: { visible: false } });
      board.create('segment', [vertices[i], [coord('h', 0), coord('h', 1)]],
        { ...fixed, strokeColor: red, dash: 2, strokeWidth: 1.2,
          strokeOpacity: () => .3 * opacity(2), visible: () => !!current && opacity(2) > 0,
          point2: { visible: false } });
    }
    const sliders = [];
    for (let i = 0; i < 3; i++) for (let axis = 0; axis < 2; axis++) {
      sliders.push(ctx.slider(`${['A', 'B', 'C'][i]} ${axis ? 'y' : 'x'}`, -1, 6, .05, vertices[i][axis ? 'Y' : 'X'](), n => {
        const p = vertices[i]; p.moveTo(axis ? [p.X(), n] : [n, p.Y()]); current = geometry(); fitView(); update();
      }));
    }
    const views = document.createElement('div'); views.className = 'figure-playback';
    views.setAttribute('role', 'group'); views.setAttribute('aria-label', 'Construction view');
    for (const [label, mode] of [['Fit full construction', 'full'], ['Focus triangle', 'triangle']]) {
      const button = document.createElement('button'); button.type = 'button'; button.className = 'button'; button.textContent = label;
      views.appendChild(button); ctx.listen(button, 'click', () => { current = geometry(); fitView(mode); update(); });
    }
    ctx.text('Coordinate changes refit the view. Nearly flat triangles retain local detail; use the view buttons to inspect distant centres or return to the triangle. Playback does not change the view.');
    function update() {
      current = geometry();
      const status = current ? `Nine-point radius R/2 = ${current.r.toFixed(3)}. ${reveal.phase < 1.2 ? 'Project the vertices to their opposite sides (green).' : reveal.phase < 2 ? 'Move halfway from each vertex towards H (red).' : 'All nine constructed points lie on the circle.'}` + viewNote : 'The vertices are collinear: there is no unique circumcircle. Move a vertex away from the line.';
      if (message.textContent !== status) message.textContent = status;
      sliders.forEach((slider, i) => slider.set(Number(vertices[Math.floor(i / 2)][i % 2 ? 'Y' : 'X']().toFixed(2))));
      board.fullUpdate();
    }
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(reveal, { phase: [0, 2], duration: 6000 });
    const playback = ctx.playback(timeline);
    ctx.root.querySelector('.figure-controls').appendChild(views);
    const dragged = () => { playback.pause(); update(); };
    const released = () => { current = geometry(); fitView(); update(); };
    for (const vertex of vertices) {
      vertex.on('drag', dragged); vertex.on('up', released);
      ctx.onCleanup(() => { vertex.off('drag', dragged); vertex.off('up', released); });
    }
    fitView(); update();
    if (typeof ResizeObserver !== 'undefined') {
      const resize = new ResizeObserver(() => { fitView(fittedMode); update(); });
      resize.observe(board.containerObj); ctx.onCleanup(() => resize.disconnect());
    }
    return { dispose() {} };
  }
});
