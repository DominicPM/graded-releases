/* A finite CTL illustration: actual successors and actual infinite paths differ.
   The two displayed models differ by exactly the edge g -> g. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const ns = 'http://www.w3.org/2000/svg';
    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = ctx.text(''); heading.classList.add('figure-readout');
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 440 310'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:30rem;height:auto;margin:auto;font-family:var(--serif)';
    ctx.root.appendChild(svg);
    const draw = (tag, attrs, text) => {
      const node = document.createElementNS(ns, tag);
      for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
      if (text !== undefined) node.textContent = text;
      svg.appendChild(node); return node;
    };
    const label = (x, y, text, size = 18) => draw('text', {
      x, y, fill: ctx.colours.ink, 'text-anchor': 'middle', 'font-size': size
    }, text);
    const edges = {
      goal: draw('path', { d: 'M113 142 L286 83', fill: 'none' }),
      bypass: draw('path', { d: 'M113 158 L286 217', fill: 'none' }),
      goalLoop: draw('path', { d: 'M300 51 C255 -5 365 -5 320 51', fill: 'none' }),
      bypassLoop: draw('path', { d: 'M320 249 C365 305 255 305 300 249', fill: 'none' })
    };
    const arrows = {
      goal: draw('path', { d: 'M274 79 L286 83 L279 94', fill: 'none' }),
      bypass: draw('path', { d: 'M279 206 L286 217 L274 221', fill: 'none' }),
      goalLoop: draw('path', { d: 'M319 38 L320 51 L332 46', fill: 'none' }),
      bypassLoop: draw('path', { d: 'M288 254 L300 249 L301 262', fill: 'none' })
    };
    for (const [x, y, name] of [[90, 150, 's'], [310, 75, 'g'], [310, 225, 'b']]) {
      draw('circle', { cx: x, cy: y, r: 25, fill: ctx.colours.background, stroke: ctx.colours.ink, 'stroke-width': 1.7 });
      label(x, y + 6, name);
    }
    label(90, 190, 'q false', 16); label(310, 117, 'q true', 16); label(310, 187, 'q false', 16);
    const goalPolicy = label(175, 27, '', 16);
    const marker = draw('circle', { r: 7, fill: ctx.colours.blue, stroke: ctx.colours.background, 'stroke-width': 2, 'aria-hidden': 'true' });
    const result = ctx.text(''); result.classList.add('figure-readout');
    const trace = ctx.text(''); trace.classList.add('figure-readout');
    const status = ctx.text(''); status.classList.add('figure-readout');
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite'); status.setAttribute('aria-atomic', 'true');
    const instructions = ctx.text('Only g satisfies the atomic formula q. Choose whether g has an actual self-loop. Play inspects both models; Previous/Next observation and the progress control expose every state without motion. Arrows are actual transitions; a thicker arrow is the one being inspected.');
    const caveat = ctx.text('The repeated-cycle notation specifies an infinite trace; a finite animation does not establish infinitude by running long enough. This JavaScript example illustrates the definitions, not kernel-checked model evaluation. No stuttering transition is inserted at a deadlock.');
    const observations = [
      ['The target deadlocks', [
        'The only transitions are s → g, s → b and b → b. The target g has no successor.',
        'The actual edge s → g witnesses EX q: its endpoint satisfies q.',
        'The finite prefix s → g reaches q, but it cannot extend to an infinite path.',
        'Every infinite path from s is s → b → b → ···. None reaches q, so EF q is false.',
        'EX q holds at s while EF q fails. Finite reachability alone supplies no infinite continuation.'
      ]],
      ['The target has an actual loop', [
        'Add exactly one transition, g → g. Both branches now have explicit infinite continuations.',
        'The actual edge s → g still witnesses EX q.',
        'The trace s → g → g → ··· takes an actual transition at every index. Position 1 witnesses q, so EF q holds.',
        'The other infinite trace s → b → b → ··· never reaches q. EF is existential: this does not remove the successful witness.',
        'The added g → g transition supplies the missing continuation. It is part of this model, not an implicit deadlock convention.'
      ]]
    ];
    const controls = make('div', ctx.root, undefined, 'figure-playback');
    controls.setAttribute('role', 'group'); controls.setAttribute('aria-label', 'Inspect CTL observations');
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose the actual target transitions');
    const state = { position: 0 }, interval = 1600;
    let current = -1, timeline, playback;
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(9, index)) * interval);
      render(); playback.sync();
    };
    const button = (parent, text, action) => {
      const node = make('button', parent, text, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(controls, 'Previous observation', () => seek(current - 1));
    const next = button(controls, 'Next observation', () => seek(current + 1));
    const deadlock = button(choices, 'Target deadlocks', () => seek(0));
    const looping = button(choices, 'Add actual g → g', () => seek(5));
    function render() {
      const index = Math.min(9, Math.floor(state.position + 1e-7));
      const model = Math.floor(index / 5), phase = index % 5, live = model === 1;
      const active = phase === 1 ? 'goal' : phase === 2 && live ? 'goalLoop' : phase === 3 ? 'bypassLoop' : '';
      if (index !== current) {
        current = index;
        heading.textContent = observations[model][0];
        goalPolicy.textContent = live ? 'Actual edge g → g added' : 'No edge leaves g';
        result.textContent = `At s: EX q is true; EF q is ${live ? 'true' : 'false'}.`;
        trace.textContent = phase === 1 ? 'One-step witness: s → g.' : phase === 2 ?
          live ? 'Infinite witness: trace(0) = s; trace(n + 1) = g for every n.' : 'Finite prefix only: s → g, then no transition.' :
          phase === 3 ? 'Infinite bypass: trace(0) = s; trace(n + 1) = b for every n.' :
          'EX inspects actual successors. EF requires an actual infinite path with q at a finite position.';
        status.textContent = `Observation ${index + 1} of 10. ${observations[model][1][phase]}`;
        svg.setAttribute('aria-label', `${observations[model][0]}. Edges s to g, s to b, b to b${live ? ', and g to g' : ''}. Only g satisfies q. ${result.textContent}`);
        for (const [key, edge] of Object.entries(edges)) {
          for (const node of [edge, arrows[key]]) {
            node.setAttribute('stroke', key === active ? ctx.colours.blue : ctx.colours.muted);
            node.setAttribute('stroke-width', key === active ? 3.5 : 1.7);
            node.style.display = key === 'goalLoop' && !live ? 'none' : '';
          }
        }
        previous.disabled = index === 0; next.disabled = index === 9;
        deadlock.setAttribute('aria-pressed', String(!live)); looping.setAttribute('aria-pressed', String(live));
      }
      // Motion follows only displayed actual edges. At a deadlock the marker stops.
      const fraction = Math.max(0, Math.min(1, state.position - index));
      const edge = active && edges[active];
      const point = edge ? edge.getPointAtLength(edge.getTotalLength() * fraction) :
        phase === 2 || phase === 4 && live ? { x: 310, y: 75 } : { x: 90, y: 150 };
      marker.setAttribute('cx', point.x); marker.setAttribute('cy', point.y);
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, 9], duration: 9 * interval });
    playback = ctx.playback(timeline, { steps: 9 });
    ctx.root.append(controls, choices, ctx.root.querySelector('.figure-controls'), result, trace, status, instructions, caveat);
    render();
    return { dispose() {} };
  }
});
