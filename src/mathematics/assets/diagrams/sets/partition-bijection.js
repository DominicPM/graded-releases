/* Constructive gluing on supplied finite partitions, not their construction. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const A = ['a0', 'a1', 'a2', 'a3'], B = ['b0', 'b1', 'b2', 'b3'];
    const R = A.map((a, i) => [a, B[i]]);
    const S = [['b0', 'a1'], ['b1', 'a0'], ['b2', 'a3'], ['b3', 'a2']];
    const X = ['a0', 'a1'], Y = ['b2', 'b3'];
    const restrict = (relation, domain) => relation.filter(([x]) => domain.includes(x));
    const image = (relation, domain) => [...new Set(restrict(relation, domain).map(([, y]) => y))];
    const converse = relation => relation.map(([x, y]) => [y, x]);
    const union = (left, right) => [...left, ...right].filter((pair, i, all) => all.findIndex(other => other[0] === pair[0] && other[1] === pair[1]) === i);
    const sameSet = (left, right) => left.length === right.length && left.every(x => right.includes(x));
    const disjoint = (left, right) => left.every(x => !right.includes(x));
    const maps = (relation, domain, range) => relation.every(([x, y]) => domain.includes(x) && range.includes(y)) && domain.every(x => relation.filter(([y]) => y === x).length === 1);
    const injection = (relation, domain, range) => maps(relation, domain, range) && new Set(relation.map(([, y]) => y)).size === relation.length;
    const surjection = (relation, domain, range) => maps(relation, domain, range) && range.every(y => relation.some(([, z]) => z === y));
    const RX = image(R, X), SY = image(S, Y);
    const forward = restrict(R, X), backward = restrict(S, Y), reversed = converse(backward), glued = union(forward, reversed);
    const partitionA = sameSet([...X, ...SY], A) && disjoint(X, SY);
    const partitionB = sameSet([...RX, ...Y], B) && disjoint(RX, Y);
    const functional = maps(glued, A, B), injective = injection(glued, A, B), onto = surjection(glued, A, B);
    if (!injection(R, A, B) || !injection(S, B, A) || !partitionA || !partitionB || !functional || !injective || !onto) throw new Error('Invalid supplied-partition illustration');
    const spelling = name => name[0] + ['₀', '₁', '₂', '₃'][Number(name[1])];
    const show = relation => relation.map(([x, y]) => `${spelling(x)}↦${spelling(y)}`).join(', ');
    const coordinates = Object.fromEntries([...A, ...B].map(name => [name, [name[0] === 'a' ? 90 : 350, [90, 150, 245, 305][Number(name[1])]]]));
    const ns = 'http://www.w3.org/2000/svg';
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 390'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:31rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    const relationText = ctx.text(''); relationText.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const observations = [
      ['Two supplied injections', 'R runs from A to B; S runs from B to A. Arrowheads, carrier labels and the direction readout distinguish the two relations.'],
      ['Verify the supplied partitions', 'A=X ⊔ S[Y] and B=R[X] ⊔ Y. Both unions cover their carriers and both pairs of pieces are disjoint. These pieces are supplied, not found by a general partition algorithm.'],
      ['Keep the forward piece', 'Restrict R to X={a₀,a₁}. This is a bijection from X onto R[X]={b₀,b₁}.'],
      ['Keep the backward piece', 'Restrict S to Y={b₂,b₃}. Its arrows still run from Y in B to S[Y] in A; they have not yet been reversed.'],
      ['Reverse only the restricted S piece', 'Taking the converse turns b₂↦a₃, b₃↦a₂ into a₃↦b₂, a₂↦b₃. The moving token follows the new direction a₂ to b₃.'],
      ['Glue the disjoint pieces', 'The relation (R restricted to X) ∪ (S restricted to Y) converse maps every element of A exactly once and reaches every element of B exactly once. The supplied domain and image disjointness justify the union.']
    ];
    const instructions = ctx.text('Play follows six observations. Use Previous/Next observation, named buttons, or the progress control for manual stepping. The upper boxes are X and R[X]; the lower boxes are S[Y] and Y. Crossing shafts are not vertices or extra relation pairs. The original S arrows point left; the restricted converse arrows point right.');
    const caveat = ctx.text('The finite example computes restrictions, images, converse and union, checks both supplied partitions, and checks the final map, injection and surjection. It is a JavaScript illustration, not kernel evaluation or a method for constructing the partitions of arbitrary injections. The linked theorem is constructive once its partitions are supplied; the general classical construction is separate.');
    const actions = make('div', ctx.root, undefined, 'figure-playback');
    actions.setAttribute('role', 'group'); actions.setAttribute('aria-label', 'Inspect the partition bijection');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose a partition observation');
    const state = { position: 0 }, interval = 1800;
    let current = -1, timeline, playback, route, token;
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
    const buttons = ['Injections', 'Supplied partitions', 'Restrict R', 'Restrict S', 'Converse S piece', 'Glue bijection']
      .map((text, index) => button(choices, text, () => seek(index)));
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    function plot(index) {
      svg.replaceChildren(); route = null; token = null;
      const label = (x, y, text, size = 17) => draw('text', { x, y, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': size }, text);
      label(90, 25, 'A'); label(350, 25, 'B');
      if (index >= 1) {
        for (const [x, y, name] of [[48, 62, 'X'], [308, 62, 'R[X]'], [48, 217, 'S[Y]'], [308, 217, 'Y']]) {
          draw('rect', { x, y, width: 84, height: 120, rx: 7, fill: 'none', stroke: ctx.colours.muted, 'stroke-width': 1.3 });
          label(x + 42, y - 9, name, 16);
        }
      }
      const arrow = ([source, target], kind) => {
        const [x, y] = coordinates[source], [a, b] = coordinates[target];
        const length = Math.hypot(a - x, b - y), ux = (a - x) / length, uy = (b - y) / length;
        const startX = x + 24 * ux, startY = y + 24 * uy, endX = a - 24 * ux, endY = b - 24 * uy;
        const colour = kind === 'R' ? ctx.colours.blue : ctx.colours.green;
        const shaft = draw('path', { d: `M${startX} ${startY} L${endX} ${endY}`, fill: 'none', stroke: colour, 'stroke-width': 2,
          'data-from': source, 'data-to': target, 'data-relation': kind });
        draw('path', { d: `M${endX - 9 * ux + 4 * uy} ${endY - 9 * uy - 4 * ux} L${endX} ${endY} L${endX - 9 * ux - 4 * uy} ${endY - 9 * uy + 4 * ux}`,
          fill: 'none', stroke: colour, 'stroke-width': 2 });
        if (index === 4 && source === 'a2') route = shaft;
      };
      const displayedR = index < 2 ? R : index === 2 || index === 5 ? forward : [];
      const displayedS = index < 2 ? S : index === 3 ? backward : index === 4 || index === 5 ? reversed : [];
      displayedR.forEach(pair => arrow(pair, 'R'));
      displayedS.forEach(pair => arrow(pair, index < 4 ? 'S' : 'S converse'));
      for (const name of [...A, ...B]) {
        const [x, y] = coordinates[name];
        draw('circle', { cx: x, cy: y, r: 21, fill: ctx.colours.background, stroke: ctx.colours.ink, 'stroke-width': 1.5 });
        label(x, y + 6, spelling(name), 19);
      }
      label(220, 372, index < 2 ? 'R: A → B; S: B → A' : index === 2 ? 'R restricted: X → R[X]' : index === 3 ? 'S restricted: Y → S[Y]' : index === 4 ? 'S converse: S[Y] → Y' : 'Both pieces now run A → B', 16);
      if (route) token = draw('circle', { r: 5, fill: ctx.colours.ink, stroke: ctx.colours.background, 'stroke-width': 1.5, 'aria-hidden': 'true' });
      svg.setAttribute('aria-label', `${observations[index][0]}. R piece: ${show(displayedR) || 'none'}. S piece${index >= 4 ? ' converse' : ''}: ${show(displayedS) || 'none'}. Carrier A={a₀,a₁,a₂,a₃}; B={b₀,b₁,b₂,b₃}.`);
    }
    function render() {
      const index = Math.min(5, Math.floor(state.position + 1e-7));
      if (index !== current) {
        current = index; heading.textContent = observations[index][0];
        readout.textContent = index === 0 ? 'Supplied injections: R=true; S=true.' : index === 5 ?
          `Glued relation: function=${functional}; injective=${injective}; surjective=${onto}.` :
          `Supplied partitions: A=X ⊔ S[Y]: ${partitionA}; B=R[X] ⊔ Y: ${partitionB}. Both pairs are disjoint.`;
        relationText.textContent = index < 2 ? `R: ${show(R)}. S: ${show(S)}.` : index === 2 ? `R restricted to X: ${show(forward)}.` :
          index === 3 ? `S restricted to Y: ${show(backward)}.` : index === 4 ? `Converse of the restricted S piece: ${show(reversed)}.` : `Final A → B pairs: ${show(glued)}.`;
        status.textContent = `Observation ${index + 1} of 6. ${observations[index][1]}`;
        previous.disabled = index === 0; next.disabled = index === 5;
        buttons.forEach((node, i) => node.setAttribute('aria-pressed', String(index === i)));
        plot(index);
      }
      if (route) {
        const point = route.getPointAtLength(route.getTotalLength() * Math.max(0, Math.min(1, state.position - index)));
        token.setAttribute('cx', point.x); token.setAttribute('cy', point.y);
      }
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, 5], duration: 5 * interval });
    playback = ctx.playback(timeline, { steps: 5 });
    ctx.root.append(actions, choices, ctx.root.querySelector('.figure-controls'), readout, relationText, status, instructions, caveat);
    render();
    return { dispose() {} };
  }
});
