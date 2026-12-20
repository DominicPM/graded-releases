/* An exact finite reduction peak on raw terms; no evaluation or typing oracle. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const state = { position: 0 };
    let rightFirst = false, lastStage = -1, lastOrder;
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style;
      parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'display:grid;gap:.8rem;min-width:0');
    scene.setAttribute('role', 'group'); scene.setAttribute('aria-label', 'A duplicated-redex reduction peak');
    const source = make('div', scene, undefined, 'text-align:center;padding:.7rem;border:1px solid var(--rule);border-radius:6px;background:var(--card)');
    make('div', source, 'T = (λx.xx)A', 'font-size:1.55rem;font-family:var(--serif)');
    make('div', source, 'A = (λy.y)z; x, y, z distinct; z is free.');
    const branches = make('div', scene, undefined, 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,230px),1fr));gap:.8rem');
    const branch = title => {
      const card = make('div', branches, undefined, 'padding:.8rem;border:1px solid var(--rule);border-radius:6px;min-width:0;background:var(--card)');
      make('div', card, title, 'font-weight:600');
      const current = make('div', card, '', 'font-family:var(--serif);font-size:1.8rem;margin:.5rem 0;min-height:2.5rem');
      const trace = make('div', card, '', 'overflow-wrap:anywhere;min-height:2.8rem;font-family:var(--serif)');
      return { card, current, trace };
    };
    const left = branch('Outer β first'), right = branch('Argument β first');
    const parallel = make('div', scene, undefined, `border:1px solid ${ctx.colours.green};border-radius:6px;padding:.8rem;text-align:center;background:var(--card)`);
    make('div', parallel, 'One parallel step from each branch', `font-weight:600;color:${ctx.colours.green}`);
    const parallelTerms = make('div', parallel, '', 'font-family:var(--serif);font-size:1.35rem;margin:.4rem 0');
    const parallelNote = make('div', parallel, '');
    const readout = ctx.text(''); readout.classList.add('figure-readout');
    readout.setAttribute('role', 'status'); readout.setAttribute('aria-live', 'polite'); readout.setAttribute('aria-atomic', 'true');
    const explanations = [
      'Stage 0/3. The original term contains an outer redex and one redex in its argument. Advance to choose each first step.',
      'Stage 1/3. Outer contraction duplicates A, giving AA. Argument contraction gives (λx.xx)z. These are two ordinary one-step reducts of T.',
      'Stage 2/3. One ordinary step from AA contracts only one copy. The right branch has reached zz, but the left has not. In contrast, AA ⇒ zz contracts both copies in one parallel step.',
      'Stage 3/3. A second ordinary step from AA reaches zz. The left branch needed two ordinary steps after the fork; one parallel step already sufficed.'
    ];
    const update = () => {
      const stage = Math.max(0, Math.min(3, Math.floor(state.position + 1e-6)));
      if (stage === lastStage && rightFirst === lastOrder) return;
      lastStage = stage; lastOrder = rightFirst;
      scene.dataset.reductionStage = String(stage);
      const middle = rightFirst ? 'Az' : 'zA';
      left.current.replaceChildren();
      const term = stage === 0 ? '—' : stage === 1 ? 'AA' : stage === 2 ? middle : 'zz';
      [...term].forEach((letter, i) => {
        const selected = stage === 1 ? i === (rightFirst ? 1 : 0) : stage === 2 && letter === 'A';
        make('span', left.current, letter, selected ? `color:${ctx.colours.red};text-decoration:underline;text-underline-offset:.2em` : '');
      });
      right.current.textContent = stage === 0 ? '—' : stage === 1 ? '(λx.xx)z' : 'zz';
      left.trace.textContent = stage === 0 ? 'No first step yet.' : stage === 1 ? 'T →β AA' : stage === 2 ? `AA →β ${middle}` : `AA →β ${middle} →β zz`;
      right.trace.textContent = stage === 0 ? 'No first step yet.' : stage === 1 ? 'T →β (λx.xx)z' : '(λx.xx)z →β zz';
      const joined = stage === 3;
      [left.card, right.card].forEach(card => card.style.borderColor = joined ? ctx.colours.green : 'var(--rule)');
      parallelTerms.textContent = stage < 2 ? 'Compare the fork after the next stage.' : 'AA ⇒ zz ⇐ (λx.xx)z';
      parallelNote.textContent = stage < 2 ? '⇒ will denote one parallel step; →β denotes one ordinary step.' : 'The left ⇒ contracts both A copies together. The right ⇐ points from (λx.xx)z towards zz.';
      const message = explanations[stage] + (stage === 2 ? ` Current left term: ${middle}; the underlined A is the remaining redex.` : '');
      if (readout.textContent !== message) readout.textContent = message;
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { position: [0, 3], duration: 6000 });
    const playback = ctx.playback(timeline, { steps: 3 });
    const controls = ctx.root.querySelector('.figure-controls');
    const choices = make('div', controls, undefined, 'display:flex;flex-wrap:wrap;gap:.6rem;align-items:center;margin-top:.6rem');
    const step = make('button', choices, 'Next reduction stage'); step.type = 'button';
    ctx.listen(step, 'click', () => {
      playback.pause(); timeline.seek(Math.min(6000, (lastStage + 1) * 2000)); update(); playback.sync();
    });
    const label = make('label', choices, 'First ordinary contraction in AA: ');
    const order = make('select', label, undefined, 'font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem');
    for (const [value, text] of [['left', 'Left copy'], ['right', 'Right copy']]) {
      const option = make('option', order, text); option.value = value;
    }
    ctx.listen(order, 'change', () => { playback.pause(); rightFirst = order.value === 'right'; update(); });
    ctx.text('Use Play or Next reduction stage, or seek with the progress slider. Underlining identifies the next ordinary redex in the duplicated branch. Change which copy contracts first to compare zA with Az. Reset returns to the original term. With reduced motion, Step advances exactly one stage.');
    ctx.text('This finite authored example uses mathematical notation for the library’s raw lambda syntax, with binder annotations omitted; it makes no typing claim. It illustrates the parallel-diamond theorem and why ordinary one-step beta reduction need not be a diamond. The displayed reductions are exact syntactic examples, not a proof of the general theorem.');
    scene.after(controls); controls.after(readout);
    update(); return { dispose() {} };
  }
});
