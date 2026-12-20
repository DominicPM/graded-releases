/* Finite joint laws and their actual moments; no random sampling or theorem evaluation. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['jsxgraph', 'anime'],
  mount(ctx) {
    const state = { t: 0 }; let family = 0, slider;
    const coordinates = [[-1, 0], [-1, 1], [0, 0], [0, 1], [1, 0], [1, 1]];
    const distribution = () => {
      const points = coordinates.map(([x, y]) => {
        const p = family === 0 ? (x < 0 ? 0 : x === y ? state.t / 2 : (1 - state.t) / 2)
          : (1 - state.t) * (y === 0 ? 1 / 9 : 2 / 9) + state.t * (y === x * x ? 1 / 3 : 0);
        return { x, y, p, active: family === 1 || x >= 0 };
      });
      const meanX = points.reduce((sum, row) => sum + row.p * row.x, 0), meanY = points.reduce((sum, row) => sum + row.p * row.y, 0);
      const varianceX = points.reduce((sum, row) => sum + row.p * (row.x - meanX) ** 2, 0);
      const varianceY = points.reduce((sum, row) => sum + row.p * (row.y - meanY) ** 2, 0);
      const covariance = points.reduce((sum, row) => sum + row.p * (row.x - meanX) * (row.y - meanY), 0);
      // Compute the sum's variance directly, rather than defining it by the displayed identity.
      const varianceSum = points.reduce((sum, row) => sum + row.p * (row.x + row.y - meanX - meanY) ** 2, 0);
      const massX = value => points.filter(row => row.x === value).reduce((sum, row) => sum + row.p, 0);
      const massY = value => points.filter(row => row.y === value).reduce((sum, row) => sum + row.p, 0);
      const joint = points.find(row => row.x === 0 && row.y === 0).p, product = massX(0) * massY(0);
      const independent = points.every(row => Math.abs(row.p - massX(row.x) * massY(row.y)) < 1e-10);
      return { points, meanX, meanY, varianceX, varianceY, covariance, varianceSum, joint, product, independent };
    };
    let current = distribution();
    const board = ctx.createBoard({ boundingbox: [-.5, 1.65, 1.5, -.55], keepaspectratio: true,
      pan: { enabled: false }, zoom: { enabled: false } });
    board.create('arrow', [[() => family === 0 ? -.3 : -1.4, 0], [1.35, 0]], { strokeColor: ctx.colours.muted, strokeWidth: 1, fixed: true, highlight: false });
    board.create('arrow', [[0, -.3], [0, 1.45]], { strokeColor: ctx.colours.muted, strokeWidth: 1, fixed: true, highlight: false });
    board.create('text', [1.3, -.15, 'X'], { fixed: true, fontSize: 17 });
    board.create('text', [-.14, .65, 'Y'], { fixed: true, fontSize: 17 });
    coordinates.forEach(([x, y], i) => {
      board.create('circle', [[x, y], () => .32 * Math.sqrt(current.points[i].p)], {
        visible: () => current.points[i].active, fixed: true, highlight: false, transitionDuration: 0,
        strokeColor: ctx.colours.blue, fillColor: ctx.colours.blue, fillOpacity: .35, strokeWidth: 2
      });
      const labelX = x === 0 ? x + .1 : x, anchor = x === 0 ? 'left' : 'middle';
      const labelOptions = { visible: () => current.points[i].active, fixed: true, highlight: false,
        fontSize: 14, anchorX: anchor, anchorY: 'bottom', cssStyle: 'font-family:var(--serif);color:var(--ink)' };
      board.create('text', [labelX, y + .45, `(${x},${y})`], labelOptions);
      board.create('text', [labelX, y + .3, () => `p=${current.points[i].p.toFixed(3)}`], labelOptions);
    });
    const graph = board.containerObj;
    const make = (tag, parent, text, style) => {
      const node = document.createElement(tag); if (text !== undefined) node.textContent = text;
      if (style) node.style.cssText = style; parent.append(node); return node;
    };
    const scene = make('div', ctx.root, undefined, 'padding:.8rem;display:grid;gap:.6rem;min-width:0');
    const parameter = make('div', scene, '', 'font-weight:600');
    const moments = make('div', scene, '', 'font-variant-numeric:tabular-nums;overflow-wrap:anywhere');
    const bar = (name, dashed) => {
      const label = make('div', scene, '');
      const track = make('div', scene, undefined, 'height:20px;border:1px solid var(--rule);background:var(--panel)');
      const fill = make('div', track, undefined, `box-sizing:border-box;height:100%;${dashed ? `border:2px dashed ${ctx.colours.green}` : `background:${ctx.colours.blue}`}`);
      return { label, fill, name };
    };
    const separate = bar('Var X + Var Y', true), sum = bar('Var(X+Y)', false);
    make('div', scene, 'Bar scale: 0 to 1. Dashed: sum of marginal variances. Solid: actual variance of the sum.', 'font-size:.9rem;color:var(--muted)');
    const factorisation = make('div', scene, '', 'font-variant-numeric:tabular-nums;overflow-wrap:anywhere');
    const outcome = ctx.text(''); outcome.classList.add('figure-readout');
    outcome.setAttribute('role', 'status'); outcome.setAttribute('aria-live', 'polite'); outcome.setAttribute('aria-atomic', 'true');
    const format = number => (Math.abs(number) < 1e-10 ? 0 : number).toFixed(4);
    const update = () => {
      current = distribution(); ctx.root.dataset.moments = JSON.stringify({ ...current, t: state.t, family });
      parameter.textContent = family === 0 ? `Bernoulli coupling: ρ = 2t−1 = ${format(2 * state.t - 1)}.` : `Uncorrelated mixture: α = t = ${format(state.t)}.`;
      const description = `E X=${format(current.meanX)}, E Y=${format(current.meanY)}; Var X=${format(current.varianceX)}, Var Y=${format(current.varianceY)}; Cov(X,Y)=${format(current.covariance)}. Correction 2Cov=${format(2 * current.covariance)}.`;
      if (moments.textContent !== description) moments.textContent = description;
      const marginal = current.varianceX + current.varianceY;
      separate.label.textContent = `${separate.name} = ${format(marginal)}`; separate.fill.style.width = `${100 * marginal}%`;
      sum.label.textContent = `${sum.name} = ${format(current.varianceSum)}`; sum.fill.style.width = `${100 * current.varianceSum}%`;
      const difference = Math.abs(current.joint - current.product) < 1e-10 ? 0 : current.joint - current.product;
      factorisation.textContent = `Independence test event: P(X=0,Y=0)=${format(current.joint)}; P(X=0)P(Y=0)=${format(current.product)}; difference ${difference.toPrecision(3)}. ${current.independent ? 'All joint cells equal their marginal products.' : 'The nonzero difference witnesses dependence.'}`;
      const kind = Math.abs(current.covariance) < 1e-10 ? 0 : Math.sign(current.covariance);
      const summary = kind < 0 ? 'Negative covariance: the variance of the sum is smaller than the sum of variances; at ρ=−1 the sum is constant.'
        : kind > 0 ? 'Positive covariance: the variance of the sum is larger than the sum of variances.'
          : current.independent ? 'Independent and uncorrelated in this finite example: the variances add.'
            : 'Uncorrelated but dependent: the variances still add. Zero covariance does not imply independence.';
      if (outcome.textContent !== summary) outcome.textContent = summary;
      slider?.set(Number(state.t.toFixed(3))); board.update();
    };
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: update });
    timeline.add(state, { t: [0, 1], duration: 8000 });
    const playback = ctx.playback(timeline);
    const controls = ctx.root.querySelector('.figure-controls');
    const choices = make('div', controls, undefined, 'display:flex;align-items:center;flex-wrap:wrap;gap:.6rem;margin:.6rem 0');
    const label = make('label', choices, 'Finite joint-law family: ', 'min-width:0;max-width:100%');
    const select = make('select', label, undefined, 'max-width:100%;font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--rule);border-radius:4px;padding:.2rem');
    ['Bernoulli: negative to positive covariance', 'Uncorrelated: independent to dependent'].forEach((text, i) => { const option = make('option', select, text); option.value = String(i); });
    ctx.listen(select, 'change', () => {
      playback.pause(); family = Number(select.value);
      board.setBoundingBox(family === 0 ? [-.5, 1.65, 1.5, -.55] : [-1.6, 1.65, 1.6, -.55], true); update();
    });
    const independent = make('button', choices, 'Independent example'); independent.type = 'button';
    ctx.listen(independent, 'click', () => { playback.pause(); timeline.seek((family === 0 ? .5 : 0) * 8000); update(); playback.sync(); });
    const endpoint = make('button', choices, 'Fully dependent endpoint'); endpoint.type = 'button';
    ctx.listen(endpoint, 'click', () => { playback.pause(); timeline.seek(8000); update(); playback.sync(); });
    slider = ctx.slider('Coupling parameter t', 0, 1, .001, 0, value => { timeline.seek(value * 8000); update(); playback.sync(); });
    controls.querySelector('.figure-parameters').style.gridTemplateColumns = 'minmax(0,1fr)';
    ctx.text('Each labelled position is a discrete outcome (X,Y); circle area is proportional to its probability. Zero-probability circles disappear but their zero labels remain. Every moment is computed directly from the displayed finite joint law, including Var(X+Y), rather than defining that variance by the covariance identity. No random sample is drawn.');
    ctx.text('First family: X,Y are Bernoulli(1/2), with P(0,0)=P(1,1)=t/2 and P(0,1)=P(1,0)=(1−t)/2. Thus Cov=ρ/4 and Var(X+Y)=(1+ρ)/2, where ρ=2t−1. Independence occurs at t=1/2; either endpoint is fully dependent.');
    ctx.text('Second family: mix the product law of X uniform on {−1,0,1} and Y Bernoulli(2/3) with the law Y=X², in proportions 1−α and α=t. Every mixture has Cov=0 and Var(X+Y)=8/9. At α>0, P(X=0,Y=0)=(1+2α)/9 differs from the marginal product 1/9. At α=1, Y is determined by X but the variables remain uncorrelated.');
    ctx.text('These finite bounded random variables satisfy the square-integrability hypotheses of variance_add. The numerical display illustrates that checked identity and its uncorrelated special case, not kernel evaluation or a proof for arbitrary probability spaces. Play varies t; Reset returns t to 0 in the selected family. Reduced motion provides manual steps. Displayed decimals are rounded.');
    graph.after(controls); controls.after(scene); scene.after(outcome); update(); return { dispose() {} };
  }
});
