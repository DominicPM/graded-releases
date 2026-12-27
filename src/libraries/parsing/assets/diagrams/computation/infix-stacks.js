/* A concrete instance of scan/reduce_before/close_group/finish with AST actions.
   Stacks are top-first, as in Language.Parser.OperatorStack. */
GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'],
  mount(ctx) {
    const examples = [
      ['Precedence', 'a + b * c'], ['Grouping', '( a + b ) * c'],
      ['Right associativity', 'a ^ b ^ c'], ['Left associativity', 'a - b - c'],
      ['Missing operand', 'a +'], ['Unmatched group', '( a + b']
    ];
    const rank = { '+': 1, '-': 1, '*': 2, '^': 3 };
    const spelling = op => ({ '*': '×', '-': '−' }[op] || op);
    const show = node => node.atom || `(${show(node.left)} ${spelling(node.op)} ${show(node.right)})`;
    const states = [], starts = [];
    for (const [example, input] of examples) {
      starts.push(states.length);
      const tokens = input.split(' '), operators = [], values = [];
      let expecting = true, cursor = 0, rejected = false;
      const record = (message, outcome = 'running') => states.push({ example, input, tokens,
        cursor, operators: [...operators], values: [...values], expecting, message, outcome });
      const reject = message => { rejected = true; record(message, 'rejected'); };
      const reduce = reason => {
        if (values.length < 2) { reject('Reduction requires a right operand and a left operand.'); return; }
        const op = operators.shift(), right = values.shift(), left = values.shift();
        values.unshift({ op, left, right });
        record(`${reason} Pop right ${show(right)}, then left ${show(left)}; push ${show(values[0])}.`);
      };
      record('Start with empty stacks, expecting an operand.');
      while (cursor < tokens.length && !rejected) {
        const token = tokens[cursor];
        if (/^[a-z]$/.test(token)) {
          if (!expecting) { reject('Adjacent atoms have no separating operator.'); break; }
          values.unshift({ atom: token }); expecting = false; cursor++;
          record(`Read atom ${token}; push its one-node tree.`);
        } else if (Object.hasOwn(rank, token)) {
          if (expecting) { reject('A binary operator has no left operand here.'); break; }
          // The formal callback is should_pop incoming pending, in that order.
          while (operators.length && operators[0] !== null && !rejected) {
            const pending = operators[0];
            const shouldPop = rank[pending] > rank[token] ||
              (rank[pending] === rank[token] && token !== '^');
            if (!shouldPop) break;
            reduce(`Before reading ${spelling(token)}, reduce pending ${spelling(pending)}.`);
          }
          if (rejected) break;
          operators.unshift(token); expecting = true; cursor++;
          record(`Read ${spelling(token)}; push it after the selected reductions.`);
        } else if (token === '(') {
          if (!expecting) { reject('An opening group cannot follow an operand without an operator.'); break; }
          operators.unshift(null); cursor++;
          record('Read (; push a group marker. Reductions cannot cross this marker.');
        } else if (token === ')') {
          if (expecting) { reject('Closing a group here would leave an operand missing.'); break; }
          while (operators.length && operators[0] !== null && !rejected) reduce('Close the group.');
          if (rejected) break;
          if (!operators.length) { reject('The closing delimiter has no opening marker.'); break; }
          operators.shift(); cursor++;
          record('Read ); remove the opening marker, retaining the grouped tree.');
        } else reject('This token has no supported syntax role.');
      }
      if (rejected) continue;
      if (expecting) { reject('Input ended while an operand was required: return Nothing.'); continue; }
      while (operators.length && !rejected) {
        if (operators[0] === null) { reject('Input ended with an unmatched opening marker: return Nothing.'); break; }
        reduce('Finish the pending operations.');
      }
      if (!rejected) {
        if (values.length !== 1) reject('Finishing requires exactly one value.');
        else record(`Return Just ${show(values[0])}. No arithmetic evaluation is asserted.`, 'accepted');
      }
    }

    const make = (tag, parent, text, className) => {
      const node = document.createElement(tag);
      if (text !== undefined) node.textContent = text;
      if (className) node.className = className;
      parent.appendChild(node); return node;
    };
    const heading = make('p', ctx.root, '', 'figure-readout');
    const input = make('div', ctx.root);
    input.setAttribute('role', 'group'); input.setAttribute('aria-label', 'Input tokens');
    input.style.cssText = 'display:flex;flex-wrap:wrap;gap:.35rem;margin:.7rem 0;font-family:var(--serif)';
    const panels = make('div', ctx.root);
    panels.style.cssText = 'display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,12rem),1fr));gap:.8rem';
    const stack = title => {
      const panel = make('div', panels); panel.style.minWidth = '0';
      make('p', panel, title, 'figure-readout');
      const list = make('ol', panel); list.setAttribute('aria-label', title);
      list.style.cssText = 'padding-left:1.6rem;margin:.4rem 0;overflow-wrap:anywhere';
      return list;
    };
    const operatorList = stack('Operators · top first'), valueList = stack('Values · top first');
    const treePanel = make('div', ctx.root);
    make('p', treePanel, 'Tree at the top of the value stack', 'figure-readout');
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 400 210'); svg.setAttribute('role', 'img');
    svg.style.cssText = 'display:block;width:100%;max-width:30rem;height:auto;margin:auto;font-family:var(--serif)';
    treePanel.appendChild(svg);
    const message = ctx.text(''); message.classList.add('figure-readout');
    message.setAttribute('role', 'status'); message.setAttribute('aria-live', 'polite'); message.setAttribute('aria-atomic', 'true');
    const instructions = ctx.text('Play follows all six examples. Use Previous/Next state, the progress control, or an example button to inspect a particular step. A highlighted token is the next unread token; reductions before it do not consume it.');
    const policy = ctx.text('This instance builds expression trees: × binds more tightly than + and −; ^ binds most tightly and associates to the right; +, − and × associate to the left. The scanner itself accepts a supplied reduction policy and typed semantic action. Its stack states do not by themselves prove arithmetic laws.');
    const controls = make('div', ctx.root, undefined, 'figure-playback');
    controls.setAttribute('role', 'group'); controls.setAttribute('aria-label', 'Inspect parser states');
    let playback, timeline, current = -1;
    const state = { position: 0 }, duration = (states.length - 1) * 850;
    const seek = index => {
      playback.pause(); timeline.seek(Math.max(0, Math.min(states.length - 1, index)) * 850);
      render(); playback.sync();
    };
    const button = (parent, label, action) => {
      const node = make('button', parent, label, 'button'); node.type = 'button';
      ctx.listen(node, 'click', action); return node;
    };
    const previous = button(controls, 'Previous state', () => seek(current - 1));
    const next = button(controls, 'Next state', () => seek(current + 1));
    const choices = make('div', ctx.root, undefined, 'figure-playback');
    choices.setAttribute('role', 'group'); choices.setAttribute('aria-label', 'Choose a parser example');
    const exampleButtons = examples.map(([name], i) => button(choices, name, () => seek(starts[i])));
    const drawTree = root => {
      svg.replaceChildren();
      svg.setAttribute('aria-label', root ? `Top expression tree: ${show(root)}` : 'The value stack is empty; no expression tree yet.');
      const draw = (tag, attrs, content) => {
        const node = document.createElementNS(ns, tag);
        for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
        if (content !== undefined) node.textContent = content;
        svg.appendChild(node); return node;
      };
      if (!root) { draw('text', { x: 200, y: 105, 'text-anchor': 'middle', fill: ctx.colours.muted, 'font-size': 18 }, 'No value yet'); return; }
      const leaves = n => n.atom ? 1 : leaves(n.left) + leaves(n.right);
      const depth = n => n.atom ? 0 : 1 + Math.max(depth(n.left), depth(n.right));
      const levels = Math.max(1, depth(root));
      const visit = (n, left, width, level) => {
        const x = left + width / 2, y = 25 + level * 155 / levels;
        if (!n.atom) {
          const first = width * leaves(n.left) / leaves(n);
          for (const [child, start, span] of [[n.left, left, first], [n.right, left + first, width - first]]) {
            const childX = start + span / 2, childY = 25 + (level + 1) * 155 / levels;
            draw('path', { d: `M${x} ${y + 14} L${childX} ${childY - 14}`, stroke: ctx.colours.muted, 'stroke-width': 1.7, fill: 'none' });
            visit(child, start, span, level + 1);
          }
        }
        draw('circle', { cx: x, cy: y, r: 16, fill: ctx.colours.background, stroke: n.atom ? ctx.colours.blue : ctx.colours.green, 'stroke-width': 2 });
        draw('text', { x, y: y + 6, 'text-anchor': 'middle', fill: ctx.colours.ink, 'font-size': 19 }, n.atom || spelling(n.op));
      };
      visit(root, 15, 370, 0);
    };
    function render() {
      const index = Math.min(states.length - 1, Math.floor(state.position + 1e-7));
      if (index === current) return;
      current = index; const item = states[index];
      heading.textContent = `${item.example} · ${item.outcome === 'running' ? item.expecting ? 'Expecting an operand' : 'Expecting an operator or end' : item.outcome === 'accepted' ? 'Accepted: Just tree' : 'Rejected: Nothing'}`;
      input.replaceChildren();
      item.tokens.forEach((token, i) => {
        const node = make('span', input, spelling(token));
        node.style.cssText = 'padding:.2rem .5rem;border:1px solid var(--rule);border-radius:.3rem';
        if (i === item.cursor) { node.style.borderColor = ctx.colours.blue; node.style.borderWidth = '3px'; node.setAttribute('aria-label', `Next token: ${spelling(token)}`); }
        else if (i < item.cursor) node.style.color = ctx.colours.muted;
      });
      if (item.cursor === item.tokens.length) make('span', input, 'end of input');
      for (const [list, entries] of [[operatorList, item.operators.map(op => op === null ? '( · group marker' : spelling(op))], [valueList, item.values.map(show)]]) {
        list.replaceChildren();
        if (!entries.length) make('li', list, 'empty');
        else entries.forEach((value, i) => make('li', list, `${i === 0 ? 'top: ' : ''}${value}`));
      }
      drawTree(item.values[0]);
      const outcome = `State ${index + 1} of ${states.length}. ${item.message}`;
      if (message.textContent !== outcome) message.textContent = outcome;
      previous.disabled = index === 0; next.disabled = index === states.length - 1;
      exampleButtons.forEach((node, i) => node.setAttribute('aria-pressed', String(item.example === examples[i][0])));
    }
    timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' }, onRender: render });
    timeline.add(state, { position: [0, states.length - 1], duration });
    playback = ctx.playback(timeline, { steps: states.length - 1 });
    // Keep explanation after the picture, controls and changing result.
    ctx.root.append(controls, choices, ctx.root.querySelector('.figure-controls'), message, instructions, policy);
    render();
    return { dispose() {} };
  }
});
