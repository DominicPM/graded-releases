/* Annotated terms, as every Graded view shows them: coloured as the editor
   colours the same names, with a variable's type and a declaration's
   documentation on hover, and the declaration opened by Cmd+Click (Ctrl+Click
   elsewhere). From the keyboard, → on a focused row visits its names, which
   ← and → move between: each shows the same description while focused, Enter
   opens a declaration, and Escape returns to the row. The page receives
   presentation data, never executable theorem content: documentation HTML is
   rebuilt from an allowlist before it is shown. */
'use strict';
const graded = (() => {
  const vscode = acquireVsCodeApi();
  const { messages, states } = window.gradedProtocol;
  // A view can bind messages to the presentation it has actually rendered.
  // This also covers actions emitted by shared term and documentation widgets.
  let context = {};
  const setContext = fields => { context = fields; };
  const send = (type, fields = {}) => vscode.postMessage({ type, ...fields, ...context });
  // Apple platforms open a declaration with ⌘-click, others with Ctrl-click.
  const mac = /mac|iphone|ipad/i.test(navigator.userAgentData?.platform ?? navigator.userAgent ?? '');
  const element = (tag, text, className) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (className) node.className = className;
    return node;
  };
  const button = (label, action, disabled = false, title) => {
    const node = element('button', label); node.type = 'button'; node.disabled = disabled;
    if (title) node.title = title;
    node.addEventListener('click', action); return node;
  };
  // File.grd:line:column, one-based: the format of proof-model's cite and of server messages.
  const { cite, decoded } = window.gradedProofState;
  /**
   * The explicit way to put a fact's name into the source: a button over the
   * end of its row, shown when the row is pointed at or focused, whose Enter
   * does the same, so that Tab need not stop at every row's button.
   */
  const insert = name => {
    const node = button('Insert', () => send(messages.insertName, { name }), false, `Insert ${name} at the cursor (Enter)`);
    node.className = 'insert';
    node.tabIndex = -1;
    return node;
  };
  /** Tell a screen reader [text] through the live [region], once: the region changes only when it has something new to say. */
  const announce = (region, text) => { if (region.textContent !== text) region.textContent = text; };

  /**
   * A term's text, each span marked with its token type and what it names.
   * Each parenthesised part is a group, which a line breaks around before it
   * breaks inside, so that a long term wraps at its structure: the
   * connectives outside the parentheses first, and a group's own lines
   * hanging under its opening parenthesis.
   */
  function term(value, className = '') {
    const node = element('span', undefined, `term ${className}`.trim());
    if (!value || typeof value.text !== 'string') return node;
    const groups = [node];
    const open = first => { const group = element('span', undefined, 'group'); groups.at(-1).append(group); groups.push(group); group.append(first); };
    const close = last => { groups.at(-1).append(last); if (groups.length > 1) groups.pop(); };
    const plain = text => {
      let start = 0;
      for (let index = 0; index < text.length; index++) {
        if (text[index] !== '(' && text[index] !== ')') continue;
        if (index > start) groups.at(-1).append(text.slice(start, index));
        if (text[index] === '(') open('('); else close(')');
        start = index + 1;
      }
      if (start < text.length) groups.at(-1).append(text.slice(start));
    };
    let at = 0;
    for (const span of value.spans || []) {
      if (span.start < at || span.end > value.text.length) continue;
      if (span.start > at) plain(value.text.slice(at, span.start));
      const text = value.text.slice(span.start, span.end);
      const token = element('span', text, `tok tok-${span.token}`);
      if (span.entity) { token.classList.add('entity'); token.dataset.kind = span.entity.kind; token.dataset.name = span.entity.name; }
      if (span.type) token.dataset.type = span.type;
      if (span.expansion) token.dataset.expansion = span.expansion;
      if (text === '(') open(token); else if (text === ')') close(token); else groups.at(-1).append(token);
      at = span.end;
    }
    plain(value.text.slice(at));
    return node;
  }

  /** The theme's colour for each token type, or the view's fallback where the theme gives none. */
  function colours(values) {
    for (const token of ['variable', 'function', 'enumMember', 'type', 'operator']) {
      if (values?.[token]) document.documentElement.style.setProperty(`--graded-${token}`, values[token]);
      else document.documentElement.style.removeProperty(`--graded-${token}`);
    }
  }

  // Every view's state names the face for terms: typeset by default, or the editor's font.
  window.addEventListener('message', event => {
    if (event.data?.type === messages.state) document.documentElement.dataset.termFont = event.data.termFont === 'editor' ? 'editor' : 'mathematical';
  });

  const allowed = new Set(['P', 'A', 'IMG', 'CODE', 'PRE', 'EM', 'STRONG', 'B', 'I', 'UL', 'OL', 'LI', 'BR', 'HR',
    'H1', 'H2', 'H3', 'H4', 'H5', 'H6', 'BLOCKQUOTE', 'TABLE', 'THEAD', 'TBODY', 'TR', 'TH', 'TD', 'SPAN', 'DIV',
    'DEL', 'SUP', 'SUB']);
  const dropped = new Set(['SCRIPT', 'STYLE', 'IFRAME', 'OBJECT', 'EMBED', 'TEMPLATE', 'SVG', 'MATH', 'FORM']);

  /**
   * Documentation HTML rebuilt from allowed elements: only typeset maths
   * images and declaration links keep attributes. [codeSpans] are the terms
   * the server parsed the inline code spans as, in order, or null for prose;
   * each such span is set as its term. Inside a link a term's names lead
   * nowhere of their own, so that the link is what they follow.
   */
  function sanitise(html, codeSpans = []) {
    let next = 0;
    const code = (source, linked) => {
      const entry = codeSpans[next];
      // Code the server did not see, such as maths shown as its source, leaves the spans in step.
      if (next >= codeSpans.length || (entry && entry.text !== source.textContent)) return undefined;
      next++;
      if (!entry) return undefined;
      const node = element('code');
      node.append(term(linked ? { text: entry.text, spans: entry.spans.map(({ start, end, token }) => ({ start, end, token })) } : entry));
      return node;
    };
    const clean = (source, inside = {}) => {
      const result = document.createDocumentFragment();
      for (const child of source.childNodes) {
        if (child.nodeType === Node.TEXT_NODE) { result.append(child.textContent); continue; }
        if (child.nodeType !== Node.ELEMENT_NODE || dropped.has(child.tagName)) continue;
        if (!allowed.has(child.tagName)) { result.append(clean(child, inside)); continue; }
        const parsed = child.tagName === 'CODE' && !inside.pre ? code(child, inside.link) : undefined;
        if (parsed) { result.append(parsed); continue; }
        if (child.tagName === 'IMG') {
          const source = child.getAttribute('src') || '';
          if (!source.startsWith('data:image/svg+xml;base64,')) continue;
          const image = element('img'); image.src = source; image.alt = child.getAttribute('alt') || '';
          result.append(image); continue;
        }
        const copy = element(child.tagName.toLowerCase());
        if (child.tagName === 'A') {
          const link = /^graded-entity:([a-z]+)\/([A-Za-z0-9%._~-]+)$/.exec(child.getAttribute('href') || '');
          if (link) { copy.className = 'entity doc-link'; copy.dataset.kind = link[1]; copy.dataset.name = decoded(link[2]); }
        }
        copy.append(clean(child, { pre: inside.pre || child.tagName === 'PRE', link: inside.link || child.tagName === 'A' }));
        result.append(copy);
      }
      return result;
    };
    return clean(new DOMParser().parseFromString(html, 'text/html').body);
  }

  const tooltip = document.getElementById('tooltip');
  /** The names the keyboard visits: those with a type or a declaration to describe. */
  const described = '.tok[data-type], .entity';
  let hovered;
  let request = 0;
  let timer;
  let hiding;
  /** The opening hint is shown on the first few declarations pointed at, then left to the view's list of keys. */
  let hints = 3;
  let hinted;

  /** Put the tooltip below [target], or above it when there is more room there, never past the window's edge. */
  function place(target) {
    const box = target.getBoundingClientRect();
    tooltip.hidden = false;
    tooltip.style.maxHeight = '';
    const room = { below: window.innerHeight - box.bottom - 8, above: box.top - 8 };
    const below = tooltip.offsetHeight <= room.below || room.below >= room.above;
    tooltip.style.maxHeight = `${Math.max(0, below ? room.below : room.above)}px`;
    tooltip.style.top = `${Math.max(0, below ? box.bottom + 4 : box.top - 4 - tooltip.offsetHeight)}px`;
    tooltip.style.left = `${Math.max(0, Math.min(box.left, window.innerWidth - tooltip.offsetWidth - 4))}px`;
  }

  function hide() {
    clearTimeout(timer);
    ++request;
    tooltip.hidden = true;
    tooltip.replaceChildren();
    for (const same of document.querySelectorAll('.tok.same')) same.classList.remove('same');
    hovered = undefined;
  }

  function expansion(text) {
    const node = element('div', undefined, 'expansion');
    node.append('Expands to ', term({ text }));
    return node;
  }

  /** A printed type, its names set as types: every name in a type is a type or a type variable. */
  function typeTerm(text) {
    const spans = [...text.matchAll(/[\p{L}_][\p{L}\p{N}_'.]*/gu)].map(name => ({ start: name.index, end: name.index + name[0].length, token: 'type' }));
    return term({ text, spans });
  }

  /** A qualified name's last component, and the namespace before it. */
  function qualified(name) {
    const parts = /^(.+)\.([^.()]+|\([^()]*\))$/.exec(name);
    return parts ? { short: parts[2], namespace: parts[1] } : { short: name, namespace: '' };
  }

  const nameTokens = { constant: 'function', type: 'type', notation: 'operator' };

  /**
   * What [token] names, typeset: a variable and its type, or a declaration's
   * short name, with its type when [signature] gives one, and its kind and
   * namespace quietly under it; then what else the signature says.
   */
  function description(token, signature = {}) {
    const fragment = document.createDocumentFragment();
    const head = element('div', undefined, 'signature');
    if (token.dataset.type) {
      head.append(element('span', token.textContent, 'tok tok-variable'), ' : ', typeTerm(token.dataset.type));
      fragment.append(head);
      return fragment;
    }
    const { kind, name } = token.dataset;
    const { short, namespace } = qualified(name);
    head.append(element('span', short, `name${nameTokens[kind] ? ` tok tok-${nameTokens[kind]}` : ''}`));
    if (signature.type) head.append(' : ', typeTerm(signature.type));
    const where = [signature.keyword ?? kind, namespace && `in ${namespace}`].filter(Boolean).join(' ');
    fragment.append(head, element('div', where, 'namespace'));
    for (const statement of signature.statements || []) {
      const line = element('div', undefined, 'statement');
      line.append(term({ text: statement.text }));
      if (statement.grade && statement.grade !== 'I') line.append(element('span', statement.grade, 'grade'));
      fragment.append(line);
    }
    for (const text of signature.lines || []) {
      const line = element('div', undefined, 'statement');
      line.append(term({ text }));
      fragment.append(line);
    }
    if (signature.source) fragment.append(element('pre', signature.source, 'source'));
    // A printed alias's own expansion, with its arguments, is more telling than the declaration's.
    if (!token.dataset.expansion && signature.expansion) fragment.append(expansion(signature.expansion));
    return fragment;
  }

  /** The tooltip's content for the hovered name: its description, any expansion, [documentation] and the hint. */
  function show(signature, documentation) {
    tooltip.replaceChildren(description(hovered, signature));
    if (hovered.dataset.expansion) tooltip.append(expansion(hovered.dataset.expansion));
    if (documentation) {
      const box = element('div', undefined, 'documentation');
      box.append(documentation);
      tooltip.append(box);
    }
    if (hinted) tooltip.append(element('div', hinted, 'hint'));
    place(hovered);
  }

  /** Show what [token] names; [keyboard] when it has the focus rather than the pointer. */
  function hover(token, keyboard = false) {
    if (token === hovered) return;
    hide();
    if (token.classList.contains('tok-variable')) {
      const scope = token.closest('.scope') || document.body;
      for (const other of scope.querySelectorAll('.tok-variable')) if (other.textContent === token.textContent) other.classList.add('same');
    }
    if (!token.dataset.type && !token.dataset.kind) return;
    hovered = token;
    hinted = token.dataset.kind && hints > 0 ? (hints -= 1, keyboard ? 'Enter to open' : `${mac ? '⌘' : 'Ctrl'}+click to open`) : undefined;
    show();
    if (token.dataset.kind) {
      const id = ++request;
      timer = setTimeout(() => send(messages.documentation, { id, kind: token.dataset.kind, name: token.dataset.name }), 300);
    }
  }

  document.addEventListener('mouseover', event => {
    const token = event.target.closest?.('.tok, .doc-link');
    if (tooltip.contains(event.target)) { clearTimeout(hiding); return; }
    if (token && !tooltip.contains(token)) { clearTimeout(hiding); hover(token); }
    else if (hovered) { clearTimeout(hiding); hiding = setTimeout(hide, 250); }
  });
  document.addEventListener('click', event => {
    const target = event.target.closest?.('.entity');
    if (!target) return;
    // Links in documentation open with a plain click; names in terms need the modifier, so text stays selectable.
    if (!target.classList.contains('doc-link') && !(mac ? event.metaKey : event.ctrlKey)) return;
    event.preventDefault();
    hide();
    send(messages.entity, { kind: target.dataset.kind, name: target.dataset.name });
  });
  /** The row a name belongs to: the focusable element that holds it. */
  const rowOf = token => token.parentElement?.closest('[tabindex], summary');

  /** Move the focus from [row] to its first name, making its names focusable and described by the tooltip. */
  function visit(row) {
    const tokens = [...row.querySelectorAll(described)];
    for (const token of tokens) { token.tabIndex = -1; token.setAttribute('aria-describedby', 'tooltip'); }
    tokens[0]?.focus();
    return tokens.length > 0;
  }

  document.addEventListener('keydown', event => {
    if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.altKey) return;
    const target = event.target;
    if (!target.matches?.(described)) {
      if (event.key === 'ArrowRight' && !target.matches?.('input, textarea') && target.querySelector && visit(target)) event.preventDefault();
      return;
    }
    const row = rowOf(target);
    const tokens = row ? [...row.querySelectorAll(described)] : [target];
    const index = tokens.indexOf(target);
    const next = { ArrowRight: tokens[index + 1], ArrowLeft: tokens[index - 1], Home: tokens[0], End: tokens.at(-1) }[event.key];
    if (next) { event.preventDefault(); next.focus(); return; }
    // Keys the name answers itself are not also the view's: Escape is not a return to the source here.
    if (event.key === 'Enter' && target.classList.contains('entity')) {
      event.preventDefault(); event.stopImmediatePropagation();
      hide();
      send(messages.entity, { kind: target.dataset.kind, name: target.dataset.name });
    } else if ((event.key === 'Escape' || event.key === 'ArrowLeft') && row) {
      event.preventDefault(); event.stopImmediatePropagation();
      hide();
      row.focus();
    }
  });
  document.addEventListener('focusin', event => { if (event.target.matches?.(described)) hover(event.target, true); });
  document.addEventListener('focusout', event => { if (event.target === hovered) hide(); });
  for (const type of ['keydown', 'keyup']) {
    document.addEventListener(type, event => document.body.classList.toggle('linking', mac ? event.metaKey : event.ctrlKey));
  }
  window.addEventListener('blur', () => { document.body.classList.remove('linking'); hide(); });
  // Scrolling the tooltip's own long documentation must not close it.
  window.addEventListener('scroll', event => { if (!tooltip.contains(event.target)) hide(); }, true);
  window.addEventListener('message', event => {
    const message = event.data;
    if (message?.type !== messages.documentation || message.id !== request || !hovered || !message.html) return;
    const { signature, html, text, codeSpans } = message.html;
    show(signature, html ? sanitise(html, codeSpans) : text ? element('pre', text) : undefined);
  });

  return { messages, states, vscode, send, setContext, element, button, cite, announce, insert, term, colours, hide, mac };
})();
