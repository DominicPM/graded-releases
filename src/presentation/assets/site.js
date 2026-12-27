'use strict';

/*
 * The generated library's pages: popups for linked declarations, occurrences
 * of a variable lit together, proofs opened and closed, the colour theme, the
 * sidebar (the page's contents, followed as the reader scrolls, and a tree of
 * the library's theories), links copied, a source page's lines lit, Mermaid
 * diagrams, and search over every declaration by name, statement and tag. Pages
 * load the library tree and, on demand, search data and small declaration-card
 * shards through script elements, so they work from a local directory.
 * Only pages with a Mermaid diagram load Mermaid, the copy the site carries.
 */
(function () {
  const remember = (key, value) => { try { localStorage.setItem(key, value); } catch (_) { /* private mode */ } };
  const forget = key => { try { localStorage.removeItem(key); } catch (_) { /* private mode */ } };
  const recall = key => { try { return localStorage.getItem(key); } catch (_) { return null; } };
  const escape = text => text.replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
  const status = document.getElementById('graded-status');
  const announce = message => { if (status) { status.textContent = ''; setTimeout(() => { status.textContent = message; }, 30); } };
  /* A URL's fragment as a site's id, or as it stands if it is not valid
     percent-encoding, as a reader may have typed or truncated it. */
  const decoded = text => { try { return decodeURIComponent(text); } catch (_) { return text; } };
  const typing = element => element && (element.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(element.tagName));
  /* A script asset, loaded through a script element; whether it loaded. An
     asset too large for one file is written in parts, which its first file
     names in window.gradedParts; loading the asset loads them all, one
     after another, since each adds to what those before it built. */
  const loadParts = (src, load) => load(src).then(loaded => {
    const parts = loaded && window.gradedParts?.get(src);
    if (!parts) return loaded;
    return parts.reduce((before, part) => before.then(done => (done === true ? load(part) : done)), Promise.resolve(true));
  });
  const loadScript = src => new Promise(resolve => {
    const script = document.createElement('script');
    script.src = src;
    script.onload = () => { script.remove(); resolve(true); };
    script.onerror = () => { script.remove(); resolve(false); };
    document.head.appendChild(script);
  });
  const loadAsset = src => loadParts(src, loadScript);

  /* Popups: declaration cards are divided among assets by the page their
     links lead to, assets/cards/NAME.js for those NAME.html holds,
     assets/cards/through/NAME.js for those an interpretation on NAME.html
     transported, and assets/cards.js for declarations no page holds. A page fetches an asset only when the
     reader points to or focuses a declaration in it. An asset brings the
     glyphs its cards' mathematics draws, which join the page's own sheet of
     glyphs. */
  const popup = document.getElementById('graded-popup');
  window.gradedCards = window.gradedCards || new Map();
  const adoptGlyphs = () => {
    const pending = window.gradedGlyphs;
    if (!pending || !pending.length) return;
    const svg = 'http://www.w3.org/2000/svg';
    let sheet = document.getElementById('graded-glyphs');
    if (!sheet) {
      sheet = document.createElementNS(svg, 'svg');
      sheet.id = 'graded-glyphs';
      sheet.setAttribute('class', 'glyphs');
      sheet.setAttribute('aria-hidden', 'true');
      sheet.appendChild(document.createElementNS(svg, 'defs'));
      document.body.prepend(sheet);
    }
    const defs = sheet.firstElementChild;
    for (const glyphs of pending.splice(0)) {
      const parsed = new DOMParser().parseFromString(`<svg xmlns="${svg}">${glyphs}</svg>`, 'image/svg+xml');
      for (const path of [...parsed.documentElement.children])
        if (!document.getElementById(path.id)) defs.appendChild(document.importNode(path, true));
    }
  };
  const cardElements = new Map(), cardLoads = new Map();
  const cardAsset = target => {
    const href = target.getAttribute('href');
    if (!href) return 'assets/cards.js';
    /* A link naming its declaration in data-e leads to another, the
       interpretation that transported it. */
    const page = href.split('#')[0].replace(/\.html$/, '');
    return target.dataset.e ? `assets/cards/through/${page}.js` : `assets/cards/${page}.js`;
  };
  /* A reference names its declaration's key in data-e, or, where it is
     empty, by its target: the fragment of a declaration on its page, or
     the page of a theory. */
  const cardKey = target => {
    if (target.dataset.e) return target.dataset.e;
    const [page, fragment] = (target.getAttribute('href') || '').split('#');
    return fragment ? decoded(fragment) : `theory:${page.replace(/\.html$/, '')}`;
  };
  const loadCard = target => {
    const key = cardKey(target);
    if (cardElements.has(key)) return Promise.resolve(cardElements.get(key));
    const asset = cardAsset(target);
    /* An asset that fails is forgotten, so that the next request asks again,
       and the popup says so in the meantime. */
    if (!cardLoads.has(asset)) cardLoads.set(asset, loadAsset(asset).then(loaded => {
      if (!loaded) cardLoads.delete(asset);
      adoptGlyphs();
      return loaded;
    }));
    return cardLoads.get(asset).then(loaded => {
      const template = document.createElement('template');
      if (!loaded) {
        announce('This declaration\'s details could not be loaded');
        template.innerHTML = '<div class="card"><div class="where">This declaration\'s details could not be loaded.</div></div>';
        return template.content.firstElementChild;
      }
      const html = window.gradedCards.get(key);
      if (!html) return null;
      template.innerHTML = html;
      const element = template.content.firstElementChild;
      cardElements.set(key, element);
      return element;
    });
  };
  let showTimer = 0, hideTimer = 0, anchor = null, popupRequest = 0, restoringFocus = false, tapped = null;
  const place = target => {
    const rect = target.getBoundingClientRect();
    popup.style.left = '0px';
    popup.style.top = '0px';
    popup.style.maxHeight = '';
    const width = popup.offsetWidth, height = popup.offsetHeight;
    const left = Math.max(8, Math.min(rect.left, window.innerWidth - width - 8));
    /* Below the name where it fits, then above it; a popup too tall for
       either takes the roomier side and scrolls. */
    const roomBelow = window.innerHeight - rect.bottom - 14, roomAbove = rect.top - 14;
    const under = height <= roomBelow || (height > roomAbove && roomBelow >= roomAbove);
    if (height > Math.max(roomBelow, roomAbove)) popup.style.maxHeight = `${Math.max(roomBelow, roomAbove)}px`;
    const shown = Math.min(height, Math.max(roomBelow, roomAbove));
    popup.style.left = `${left}px`;
    popup.style.top = `${under ? rect.bottom + 6 : rect.top - shown - 6}px`;
  };
  const hide = () => {
    clearTimeout(showTimer);
    clearTimeout(hideTimer);
    popupRequest++;
    if (anchor) anchor.removeAttribute('aria-describedby');
    popup.hidden = true;
    popup.removeAttribute('aria-busy');
    anchor = null;
    tapped = null;
  };
  /* Closing a popup from inside it restores the name's focus, which is part
     of the dismissal rather than a new request for the popup. */
  const dismiss = () => {
    const back = anchor && popup.contains(document.activeElement) ? anchor : null;
    hide();
    if (!back) return;
    restoringFocus = true;
    try { back.focus(); } finally { restoringFocus = false; }
  };
  /* A card already loaded describes its reference as the reference takes
     the focus. One whose asset must first be loaded arrives after the
     focus has been announced, so it is announced itself, its kind, place
     and summary, if its reference still has the focus. */
  const spoken = card => ['.where', '.summary']
    .map(part => card.querySelector(part)?.textContent.replace(/\s+/g, ' ').trim()).filter(Boolean).join('. ');
  const show = target => {
    const request = ++popupRequest;
    const key = cardKey(target), waited = !cardElements.has(key);
    popup.setAttribute('aria-busy', 'true');
    loadCard(target).then(found => {
      if (request !== popupRequest) return;
      popup.removeAttribute('aria-busy');
      if (!found || !target.isConnected) return;
      if (anchor && anchor !== target) anchor.removeAttribute('aria-describedby');
      anchor = target;
      const card = found.cloneNode(true);
      if (target.dataset.expansion) {
        const expansion = document.createElement('div');
        expansion.className = 'expands';
        const type = document.createElement('code');
        type.textContent = target.dataset.expansion;
        expansion.append('Expands to ', type);
        card.querySelector('.sig')?.after(expansion);
      }
      popup.replaceChildren(card);
      popup.hidden = false;
      target.setAttribute('aria-describedby', 'graded-popup');
      place(target);
      if (waited && cardElements.has(key) && document.activeElement === target) announce(spoken(card));
    });
  };
  const schedule = target => {
    clearTimeout(hideTimer);
    if (anchor === target) return;
    clearTimeout(showTimer);
    showTimer = setTimeout(() => show(target), anchor ? 60 : 280);
  };
  const release = () => {
    clearTimeout(showTimer);
    hideTimer = setTimeout(hide, 220);
  };
  if (popup) {
    document.addEventListener('mouseover', event => {
      const target = event.target.closest('[data-e]');
      if (target && !popup.contains(target)) schedule(target);
      else if (popup.contains(event.target)) clearTimeout(hideTimer);
    });
    document.addEventListener('mouseout', event => {
      const target = event.target.closest('[data-e]');
      if ((target && !popup.contains(target)) || popup.contains(event.target)) release();
    });
    document.addEventListener('focusin', event => {
      const target = event.target.closest('[data-e]');
      if (target && !restoringFocus) show(target); else if (!popup.contains(event.target)) hide();
    });
    /* Tab passes from name to name; a name's popup shows as it is reached.
       Alt+Down moves into the popup. Shift+Tab from its first link moves
       back to the name, and Tab past its last link closes the popup and
       returns to the name, so that Tab carries on through the page. */
    document.addEventListener('keydown', event => {
      if (popup.hidden || !anchor) return;
      const focusable = [...popup.querySelectorAll('a[href], button')];
      if (!focusable.length) return;
      const active = document.activeElement;
      if (event.key === 'ArrowDown' && event.altKey && active === anchor) { event.preventDefault(); focusable[0].focus(); }
      else if (event.key === 'Tab' && event.shiftKey && active === focusable[0]) { event.preventDefault(); anchor.focus(); }
      else if (event.key === 'Tab' && !event.shiftKey && active === focusable[focusable.length - 1]) { event.preventDefault(); dismiss(); }
    });
    window.addEventListener('scroll', () => { if (anchor) place(anchor); }, { passive: true });
    /* A finger has no hover: a name's first tap shows its popup, and a
       second tap follows it. */
    let pointer = '';
    document.addEventListener('pointerdown', event => { pointer = event.pointerType; }, { capture: true, passive: true });
    document.addEventListener('click', event => {
      if (pointer !== 'touch') return;
      const target = event.target.closest('a[data-e]');
      if (!target || popup.contains(target)) return;
      if (tapped === target) { tapped = null; return; }
      event.preventDefault();
      tapped = target;
      if (anchor !== target) show(target);
    });
  }

  /* A declaration's head toggles its elaborated statement and its users,
     which open inside its source panel. */
  document.addEventListener('click', event => {
    const toggle = event.target.closest('.decl-head .toggle[aria-controls]');
    if (!toggle) return;
    const body = document.getElementById(toggle.getAttribute('aria-controls'));
    if (!body) return;
    const open = body.hidden;
    body.hidden = !open;
    toggle.setAttribute('aria-expanded', String(open));
  });

  /* A much-used declaration lists its first users; the rest are loaded when
     asked for. */
  document.addEventListener('click', event => {
    const button = event.target.closest('.more-uses');
    if (!button || button.disabled) return;
    const list = button.previousElementSibling, { key, asset } = button.dataset;
    const fill = () => {
      const users = window.gradedUses?.get(key);
      if (!users) return false;
      const first = list.children.length;
      list.insertAdjacentHTML('beforeend', users.map(([href, name, home]) =>
        `<li><a href="${escape(href)}"><code>${escape(name)}</code></a>${home ? `<span class="in">${escape(home)}</span>` : ''}</li>`).join(''));
      button.remove();
      list.children[first]?.querySelector('a').focus();
      announce(`${list.children.length} users shown`);
      return true;
    };
    if (fill()) return;
    button.disabled = true;
    const failed = () => {
      button.disabled = false;
      button.textContent = 'They could not be loaded. Try again';
      announce('The further users could not be loaded');
    };
    loadAsset(asset).then(loaded => { if (!loaded || !fill()) failed(); });
  });

  /* A variable's occurrences in one declaration light up together. */
  let lit = [];
  /* On a source page a declaration is a run of lines, marked at its first;
     a line outside any declaration stands alone. */
  const declarationOf = variable => {
    const line = variable.closest('.listing .line');
    if (!line) return [variable.closest('article, .card, pre') || document.body];
    for (let start = line, distance = 0; start; start = start.previousElementSibling, distance++) {
      if (!start.dataset.lines) continue;
      if (Number(start.dataset.lines) <= distance) break;
      const lines = [];
      for (let each = start, count = Number(start.dataset.lines); each && count > 0; each = each.nextElementSibling, count--) lines.push(each);
      return lines;
    }
    return [line];
  };
  document.addEventListener('mouseover', event => {
    const variable = event.target.closest('.v');
    if (variable && lit.includes(variable)) return;
    for (const element of lit) element.classList.remove('same');
    lit = [];
    if (!variable) return;
    for (const scope of declarationOf(variable))
      for (const element of scope.querySelectorAll('.v'))
        if (element.textContent === variable.textContent) { element.classList.add('same'); lit.push(element); }
  });

  /* Proofs: one switch for the page, remembered across pages. */
  const proofs = () => document.querySelectorAll('details.proof');
  const proofsButtons = document.querySelectorAll('.toggle-proofs');
  const setProofs = open => {
    for (const details of proofs()) details.open = open;
    for (const button of proofsButtons) button.setAttribute('aria-pressed', String(open));
  };
  if (recall('graded-proofs') === 'open') setProofs(true);
  for (const button of proofsButtons) {
    if (!proofs().length) button.hidden = true;
    button.addEventListener('click', () => {
      const open = ![...proofs()].every(details => details.open);
      setProofs(open);
      remember('graded-proofs', open ? 'open' : 'closed');
      announce(open ? 'Every proof expanded' : 'Every proof collapsed');
    });
  }

  /* A link to a line of a source page lights the lines of the declaration
     that begins there; a link into a collapsed proof opens it. */
  const litLines = [];
  const reveal = () => {
    for (const line of litLines) line.classList.remove('lit');
    litLines.length = 0;
    if (!location.hash) return;
    const target = document.getElementById(decoded(location.hash.slice(1)));
    if (!target) return;
    for (let details = target.closest('details'); details; details = details.parentElement.closest('details')) details.open = true;
    const expander = target.closest('.expander[hidden]');
    if (expander) {
      expander.hidden = false;
      const toggle = document.querySelector(`.toggle[aria-controls="${CSS.escape(expander.id)}"]`);
      if (toggle) toggle.setAttribute('aria-expanded', 'true');
    }
    if (target.classList.contains('line')) {
      let line = target;
      for (let count = Number(target.dataset.lines || 1); count > 0 && line; count--, line = line.nextElementSibling) {
        line.classList.add('lit');
        litLines.push(line);
      }
    }
  };
  window.addEventListener('hashchange', reveal);
  reveal();
  /* A source line's number, which the stylesheet draws, leads to the line:
     a click on the line outside its text lands on the line itself. */
  document.addEventListener('click', event => {
    const line = event.target;
    if (line.classList && line.classList.contains('line') && line.closest('.listing')) location.hash = line.id;
  });
  /* Print with every proof open, and leave the page as it was. */
  let closedForPrint = [];
  window.addEventListener('beforeprint', () => {
    closedForPrint = [...proofs()].filter(details => !details.open);
    for (const details of closedForPrint) details.open = true;
  });
  window.addEventListener('afterprint', () => {
    for (const details of closedForPrint) details.open = false;
    closedForPrint = [];
  });

  /* Theme: the system's, unless the reader chose the other one. Choosing
     the system's own theme again returns to following the system. */
  const themeButton = document.querySelector('.toggle-theme');
  const root = document.documentElement;
  const systemDark = matchMedia('(prefers-color-scheme: dark)');
  const system = () => (systemDark.matches ? 'dark' : 'light');
  /* Without light-dark() the style sheet shows the light scheme alone. */
  const schemes = typeof CSS !== 'undefined' && CSS.supports('color', 'light-dark(#000, #fff)');
  const dark = () => schemes && (root.dataset.theme || system()) === 'dark';
  const labelTheme = () => {
    if (!themeButton) return;
    const next = dark() ? 'light' : 'dark';
    const label = root.dataset.theme && next === system()
      ? `Return to the system's ${next} theme` : `Switch to the ${next} theme`;
    themeButton.setAttribute('aria-label', label);
    themeButton.title = label;
  };
  labelTheme();
  const themeChanged = new Set([labelTheme]);
  systemDark.addEventListener('change', () => { for (const changed of themeChanged) changed(); });
  if (themeButton) themeButton.addEventListener('click', () => {
    const next = dark() ? 'light' : 'dark';
    if (next === system()) {
      delete root.dataset.theme;
      forget('graded-theme');
    } else {
      root.dataset.theme = next;
      remember('graded-theme', next);
    }
    for (const changed of themeChanged) changed();
    announce(`The ${next} theme`);
  });

  /* Copying a declaration's link. */
  const copy = text => {
    if (navigator.clipboard && window.isSecureContext) return navigator.clipboard.writeText(text);
    return new Promise((resolve, reject) => {
      const area = document.createElement('textarea');
      area.value = text;
      area.setAttribute('readonly', '');
      area.style.position = 'fixed';
      area.style.opacity = '0';
      document.body.appendChild(area);
      area.select();
      try { document.execCommand('copy') ? resolve() : reject(); } catch (error) { reject(error); }
      area.remove();
    });
  };
  document.addEventListener('click', event => {
    const button = event.target.closest('.copy-link');
    if (!button) return;
    const url = new URL(button.dataset.href, document.baseURI).href;
    copy(url).then(() => {
      button.classList.add('copied');
      announce('Link copied');
      setTimeout(() => button.classList.remove('copied'), 1600);
    }, () => { window.prompt('Copy this link', url); });
  });

  /* Mermaid diagrams are drawn by Mermaid itself, the release the site
     carries, loaded only by pages that have one: an ordinary script, so
     that it loads from disk as when served. They are drawn in the page's
     own colours and serif, and named by their captions; each is drawn again
     when the theme changes. If a diagram fails, the failure is reported and
     its source stays in view. */
  const diagrams = [...document.querySelectorAll('pre.mermaid')];
  if (diagrams.length) {
    const sources = new Map(diagrams.map(element => [element, element.textContent]));
    let mermaid = null;
    const colour = (() => {
      const probe = document.createElement('span');
      probe.hidden = true;
      return token => {
        if (!probe.isConnected) document.body.appendChild(probe);
        probe.style.color = `var(${token})`;
        return getComputedStyle(probe).color;
      };
    })();
    const draw = async () => {
      const [ink, muted, faint, rule, panel, card] = ['--ink', '--muted', '--faint', '--rule', '--panel', '--card'].map(colour);
      mermaid.initialize({ startOnLoad: false, securityLevel: 'strict', theme: 'base',
        fontFamily: '"Source Serif 4", Georgia, serif',
        themeVariables: { darkMode: dark(), background: card, fontFamily: '"Source Serif 4", Georgia, serif', fontSize: '16px',
          primaryColor: panel, primaryTextColor: ink, primaryBorderColor: faint, secondaryColor: panel, tertiaryColor: card,
          mainBkg: panel, nodeBorder: faint, lineColor: muted, textColor: ink, titleColor: ink,
          clusterBkg: card, clusterBorder: rule, edgeLabelBackground: card } });
      for (const [element, source] of sources) {
        element.removeAttribute('data-processed');
        element.textContent = source;
        try {
          await mermaid.run({ nodes: [element] });
        } catch (error) {
          console.error('Mermaid could not draw a diagram:', error);
        }
        const svg = element.querySelector('svg');
        element.classList.toggle('undrawn', !svg);
        if (!svg) continue;
        svg.setAttribute('role', 'img');
        svg.setAttribute('aria-label', element.dataset.alt || 'A diagram');
        for (const name of ['aria-roledescription', 'aria-labelledby', 'aria-describedby']) svg.removeAttribute(name);
      }
    };
    // One drawing at a time: a theme change waits for the drawing under way.
    let drawing = Promise.resolve();
    const redraw = () => (drawing = drawing.then(draw));
    new Promise((resolve, reject) => {
      const script = document.createElement('script');
      script.src = 'assets/mermaid/mermaid.min.js';
      script.onload = () => resolve(window.mermaid);
      script.onerror = reject;
      document.head.appendChild(script);
    })
      .then(loaded => { mermaid = loaded; return document.fonts.ready; })
      .then(() => redraw())
      .catch(() => { for (const element of diagrams) element.classList.add('undrawn'); });
    themeChanged.add(() => { if (mermaid) redraw(); });
  }

  /* The sidebar: tabs for the page's contents and the library, and on a
     narrow screen a drawer behind the menu button. */
  const sidebar = document.getElementById('sidebar');
  const tabs = sidebar ? [...sidebar.querySelectorAll('[role="tab"]')] : [];
  const menu = document.querySelector('.bar .menu');
  const tree = sidebar && sidebar.querySelector('.tree-root');
  let treeBuilt = false;

  /* The library tree, drawn from the theories' names: a directory's own
     theory, the one named D.D inside directory D, is its directory's
     link. The names are loaded only when the tree is first shown, and a
     directory's entries are written only when it is opened, so that the
     page does not grow with the library. */
  let treeLoading = null;
  const loadTree = () => treeLoading ??= loadAsset('assets/library-tree.js').then(loaded => {
    if (!loaded) { window.gradedTree = undefined; treeLoading = null; }
  });
  const filter = sidebar && sidebar.querySelector('.tree .filter');
  /* A filter opens the directories of what it finds when that is few enough
     to read through. */
  const openMatches = 200;
  let treeDirectories = new Map(), drawEntries = null;
  const buildTree = () => {
    if (!tree) return;
    if (!window.gradedTree) {
      loadTree().then(() => {
        if (window.gradedTree) { buildTree(); revealCurrent(); }
        else tree.innerHTML = '<li class="empty">The library could not be loaded. <a href="index.html#subjects">The library by subject</a></li>';
      });
      return;
    }
    const wanted = filter ? filter.value.trim().toLowerCase() : '';
    const current = document.body.dataset.theory || '';
    const root = { children: new Map(), theory: null, count: 0 };
    let matches = 0;
    for (const [name, count] of window.gradedTree) {
      if (wanted && !name.toLowerCase().includes(wanted)) continue;
      matches++;
      const parts = name.split('.');
      let node = root;
      const last = parts.length - 1;
      const directory = last > 0 && parts[last] === parts[last - 1];
      for (const part of directory ? parts.slice(0, last) : parts) {
        if (!node.children.has(part)) node.children.set(part, { children: new Map(), theory: null, count: 0 });
        node = node.children.get(part);
      }
      node.theory = name;
      node.count = count;
    }
    const expanded = wanted && matches <= openMatches;
    const link = (node, label) => {
      const here = node.theory === current;
      const title = node.count ? ` title="${escape(node.theory)}: ${node.count} result${node.count === 1 ? '' : 's'}"` : ` title="${escape(node.theory)}"`;
      return `<a href="${escape(node.theory)}.html"${here ? ' aria-current="page"' : ''}${title}>${escape(label)}</a>`;
    };
    const directories = new Map();
    const entries = (node, path) => [...node.children.keys()].sort((a, b) => a.localeCompare(b)).map(name => {
      const child = node.children.get(name);
      const full = path ? `${path}.${name}` : name;
      if (!child.children.size) return `<li>${link(child, name)}</li>`;
      directories.set(full, child);
      const open = expanded || current === full || current.startsWith(`${full}.`);
      const label = child.theory ? link(child, name) : escape(name);
      return `<li><details${open ? ' open' : ''} data-path="${escape(full)}"><summary>${label}</summary><ul>${open ? entries(child, full) : ''}</ul></details></li>`;
    }).join('');
    const drawn = entries(root, '');
    const crowded = wanted && !expanded ? `<li class="note">${matches} theories match; open a directory to see its own.</li>` : '';
    tree.innerHTML = crowded + (drawn || '<li class="empty">No theory matches.</li>');
    treeDirectories = directories;
    drawEntries = entries;
    treeBuilt = true;
  };
  if (tree) tree.addEventListener('toggle', event => {
    const details = event.target, list = details.lastElementChild;
    if (!details.open || list.childElementCount) return;
    const path = details.dataset.path;
    list.innerHTML = drawEntries(treeDirectories.get(path), path);
  }, true);
  if (filter) {
    let waiting = 0;
    filter.addEventListener('input', () => { clearTimeout(waiting); waiting = setTimeout(buildTree, 120); });
  }
  const revealCurrent = () => {
    const here = tree && tree.querySelector('[aria-current="page"]');
    if (here) {
      const panel = here.closest('.panel');
      panel.scrollTop = here.offsetTop - panel.offsetTop - panel.clientHeight / 3;
    }
  };
  const selectTab = (tab, focus) => {
    for (const other of tabs) {
      const selected = other === tab;
      other.setAttribute('aria-selected', String(selected));
      other.tabIndex = selected ? 0 : -1;
      const panel = document.getElementById(other.getAttribute('aria-controls'));
      if (panel) panel.hidden = !selected;
    }
    if (tab.id === 'tab-library') { if (!treeBuilt) buildTree(); revealCurrent(); }
    if (focus) tab.focus();
  };
  for (const tab of tabs) {
    tab.addEventListener('click', () => selectTab(tab, false));
    tab.addEventListener('keydown', event => {
      const index = tabs.indexOf(tab);
      if (event.key === 'ArrowRight' || event.key === 'ArrowLeft') {
        event.preventDefault();
        selectTab(tabs[(index + (event.key === 'ArrowRight' ? 1 : tabs.length - 1)) % tabs.length], true);
      } else if (event.key === 'Home') { event.preventDefault(); selectTab(tabs[0], true); }
      else if (event.key === 'End') { event.preventDefault(); selectTab(tabs[tabs.length - 1], true); }
    });
  }
  /* A page whose only tab is the library shows the tree at once, unless the
     sidebar is a closed drawer; opening the drawer then builds it. */
  const selected = tabs.find(tab => tab.getAttribute('aria-selected') === 'true');
  const inDrawer = matchMedia('(max-width: 62rem)');
  const showSelected = () => {
    if (selected && selected.id === 'tab-library' && !treeBuilt && !inDrawer.matches) { buildTree(); requestAnimationFrame(revealCurrent); }
  };
  inDrawer.addEventListener('change', showSelected);
  showSelected();

  const drawer = open => {
    if (!menu) return;
    document.body.classList.toggle('navigating', open);
    menu.setAttribute('aria-expanded', String(open));
    menu.setAttribute('aria-label', open ? 'Hide navigation' : 'Show navigation');
    if (open) {
      const tab = tabs.find(each => each.getAttribute('aria-selected') === 'true') || tabs[0];
      if (tab) selectTab(tab, true);
      else sidebar?.querySelector('.book-navigation a[aria-current="page"], .book-navigation a')?.focus();
    }
  };
  if (menu) {
    menu.addEventListener('click', () => drawer(!document.body.classList.contains('navigating')));
    document.addEventListener('click', event => {
      if (!document.body.classList.contains('navigating')) return;
      if (event.target.closest('#sidebar a')) drawer(false);
      else if (!event.target.closest('#sidebar') && !event.target.closest('.bar .menu')) drawer(false);
    });
  }

  /* Regions that scroll sideways, wide diagrams, tables and code, join the
     keyboard's order while they overflow, so that the keyboard can scroll
     them. Keys are handled explicitly: WebKit does not consistently scroll
     focused overflow regions with the horizontal arrow keys. A name cut
     short in the outline is given whole as its title. */
  const scrollers = { 'diagram-viewport': 'Diagram', 'doc-table': 'Table', source: 'Source', listing: 'Source' };
  const overflowing = () => {
    for (const region of document.querySelectorAll('.diagram-viewport, .doc-table, .source, .listing')) {
      const wide = region.scrollWidth > region.clientWidth + 1;
      if (wide === (region.tabIndex === 0)) continue;
      if (wide) {
        region.tabIndex = 0;
        region.setAttribute('role', 'region');
        if (!region.hasAttribute('aria-label')) {
          const kind = Object.keys(scrollers).find(name => region.classList.contains(name));
          region.setAttribute('aria-label', `${scrollers[kind]}, scrolling sideways`);
        }
      } else {
        region.removeAttribute('tabindex');
        region.removeAttribute('role');
      }
    }
    for (const link of document.querySelectorAll('.outline li.entry a'))
      if (link.scrollWidth > link.clientWidth) link.title = link.textContent; else link.removeAttribute('title');
  };
  let resizing = 0;
  window.addEventListener('resize', () => { cancelAnimationFrame(resizing); resizing = requestAnimationFrame(overflowing); });
  (document.fonts ? document.fonts.ready : Promise.resolve()).then(overflowing);
  document.addEventListener('keydown', event => {
    const viewport = event.target;
    if (!viewport?.matches?.('.diagram-viewport, .doc-table, .source, .listing')
        || event.altKey || event.ctrlKey || event.metaKey || viewport.scrollWidth <= viewport.clientWidth) return;
    let left;
    if (event.key === 'ArrowLeft') left = viewport.scrollLeft - Math.max(40, viewport.clientWidth / 4);
    else if (event.key === 'ArrowRight') left = viewport.scrollLeft + Math.max(40, viewport.clientWidth / 4);
    else if (event.key === 'Home') left = 0;
    else if (event.key === 'End') left = viewport.scrollWidth;
    else return;
    event.preventDefault(); viewport.scrollLeft = left;
  });

  /* A name linked to a declaration on no page still shows its popup, so the
     keyboard reaches it too. */
  for (const name of document.querySelectorAll('span.ref[data-e]')) name.tabIndex = 0;

  /* The outline marks the section or declaration being read, and keeps it
     in view. */
  const outline = new Map();
  for (const link of document.querySelectorAll('.outline a[href]')) {
    const here = new URL(location.href), target = new URL(link.href);
    if (target.pathname === here.pathname && target.hash)
      outline.set(decoded(target.hash.slice(1)), link);
  }
  if (outline.size) {
    const targets = [...outline.keys()].map(id => document.getElementById(id)).filter(Boolean);
    const panel = document.getElementById('panel-contents') || sidebar;
    let current = null, pending = false;
    const mark = () => {
      pending = false;
      let found = targets[0];
      const bottom = window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 4;
      for (const target of targets) {
        if (target.getBoundingClientRect().top < (bottom ? window.innerHeight * 0.6 : 140)) found = target; else break;
      }
      if (found === current) return;
      if (current) outline.get(current.id).classList.remove('current');
      current = found;
      if (!current) return;
      const link = outline.get(current.id);
      link.classList.add('current');
      if (panel && !panel.hidden) {
        const top = link.getBoundingClientRect().top - panel.getBoundingClientRect().top + panel.scrollTop;
        if (top < panel.scrollTop || top > panel.scrollTop + panel.clientHeight - 40)
          panel.scrollTop = top - panel.clientHeight / 3;
      }
    };
    window.addEventListener('scroll', () => { if (!pending) { pending = true; requestAnimationFrame(mark); } }, { passive: true });
    mark();
  }

  /* Search over every declaration: its names and tags, loaded when the
     reader begins to search, and its complete statements and article text, loaded in
     shards as a query needs them. */
  const input = document.getElementById('graded-search');
  const results = document.getElementById('graded-results');
  const resultList = document.getElementById('graded-results-list');
  const searchStatus = results && results.querySelector('.search-status');
  /* A phone's search box is narrow: its placeholder says only what it is. */
  const narrow = matchMedia('(max-width: 40rem)');
  if (input) {
    const placeholder = input.placeholder;
    const fit = () => { input.placeholder = narrow.matches ? 'Search' : placeholder; };
    narrow.addEventListener('change', fit);
    fit();
  }
  /* Statements and prose are searched by their tokens: a run of letters,
     digits, underscores and primes, or a single symbol, so that `∘` finds
     a composition, `x∈A` finds `x ∈ A`, and `ring` finds "ring" and
     "rings" but not "string". A text is kept as its tokens between single
     spaces; a typed word is found where its tokens occur in order, the
     last a prefix when it is a word. */
  const wordy = /[\p{L}\p{N}_']/u;
  const spaced = text => ` ${text.toLowerCase().replace(/[^\p{L}\p{N}_'\s]/gu, ' $& ').replace(/\s+/g, ' ').trim()} `;
  const phrase = parts => ` ${parts.join(' ')}${wordy.test(parts[parts.length - 1]) ? '' : ' '}`;
  const query = word => { const parts = spaced(word).trim().split(' '); return { word, parts, phrase: phrase(parts) }; };
  /* Where the typed words occur in a text: each word whole, its tokens in
     sequence whatever the spacing between them and its last word token a
     prefix, and, for highlighting, any one of its tokens alone, a word token
     then as a whole word. A word token begins a word. */
  const occurrences = words => {
    if (!words.length) return { whole: null, marked: null };
    const token = part => (wordy.test(part) ? "(?<![\\p{L}\\p{N}_'])" : '') + part.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const whole = words.map(word => word.parts.map(token).join('\\s*'));
    const parts = [...new Set(words.flatMap(word => word.parts))].sort((a, b) => b.length - a.length)
      .map(part => token(part) + (wordy.test(part) ? "(?![\\p{L}\\p{N}_'])" : ''));
    return { whole: new RegExp(whole.join('|'), 'iu'), marked: new RegExp(whole.concat(parts).join('|'), 'giu') };
  };
  let rows = null, lowered = null, terms = null, perText = 1, loading = null, failed = false, active = 0;
  const tokens = [];
  /* A link's fragment as the site writes it: unreserved ASCII as it
     stands, every other byte of its UTF-8 percent-encoded. */
  const fragment = text => Array.from(new TextEncoder().encode(text), byte => {
    const character = String.fromCharCode(byte);
    return /[A-Za-z0-9._~-]/.test(character) ? character : `%${byte.toString(16).toUpperCase().padStart(2, '0')}`;
  }).join('');
  /* The index names each theory, kind and keyword once; a row names its
     theory and its name within it, and gives a link only where the name
     does not. Each row is spelled out as kind, name, link, keyword, tags
     and grades. */
  const decode = ({ words, theories, entries }) => entries.map(([kind, keyword, theory, local, tags = [], grades = [], anchor]) => {
    const home = theories[theory];
    const name = Array.isArray(local) ? local[0] : local === '' ? home : `${home}.${local}`;
    const page = `${home}.html`;
    const href = local === '' && anchor === undefined ? page : `${page}#${anchor ?? fragment(`${words[kind]}:${name}`)}`;
    return [words[kind], name, href, words[keyword], tags, grades];
  });
  /* Load a script, resolving to whether it loaded, or to null if it was
     still waiting when a later query abandoned it. Only so many load at
     once: a query can need a large part of the library's text. Its element
     goes when it is done; what it defined stays. */
  const scriptsAtOnce = 16;
  const waitingScripts = [];
  let loadingScripts = 0;
  const nextScripts = () => {
    while (loadingScripts < scriptsAtOnce && waitingScripts.length) {
      const { src, resolve } = waitingScripts.shift();
      loadingScripts++;
      const script = document.createElement('script');
      const finish = loaded => { script.remove(); loadingScripts--; resolve(loaded); nextScripts(); };
      script.src = src;
      script.onload = () => finish(true);
      script.onerror = () => finish(false);
      document.head.appendChild(script);
    }
  };
  const fetchScript = src => new Promise(resolve => { waitingScripts.push({ src, resolve }); nextScripts(); });
  const abandonWaiting = () => { for (const { resolve } of waitingScripts.splice(0)) resolve(null); };
  /* An index that fails to load is reported, and asked for again when the
     search is next used. */
  const load = () => {
    if (rows || loading) return loading;
    loading = Promise.all([fetchScript('assets/search-index.js'), loadParts('assets/search/entries.js', fetchScript)]).then(([loaded, entriesLoaded]) => {
      const index = window.gradedSearch;
      const entries = window.gradedSearchEntries;
      failed = !loaded || !entriesLoaded || !Array.isArray(entries) || !Array.isArray(index?.terms) || !(index.text > 0);
      if (failed) { loading = null; return; }
      rows = decode({ ...index, entries });
      lowered = rows.map(row => [row[1].toLowerCase(), (row[4] || []).map(tag => tag.toLowerCase())]);
      terms = new Set(index.terms);
      perText = index.text;
    });
    return loading;
  };
  /* Statements and prose are read in shards: a shard of terms says which
     entries have the words that begin with its key, and a shard of text
     holds a run of entries' statements and prose. Each is loaded once, when
     a query first needs it; one that fails stays failed until the search
     is next typed into, and is then asked for again. */
  const shards = new Map();
  const hex = text => Array.from(new TextEncoder().encode(text), byte => byte.toString(16).padStart(2, '0')).join('');
  const termPath = key => `assets/search/terms/${hex(key)}.js`;
  const textPath = number => `assets/search/text/${number}.js`;
  const shard = (path, read) => {
    let entry = shards.get(path);
    if (!entry) {
      entry = { state: 'loading' };
      entry.promise = loadParts(path, fetchScript).then(loaded => {
        if (loaded === null) { shards.delete(path); return; }
        entry.data = loaded ? read() : undefined;
        entry.state = entry.data === undefined ? 'failed' : 'loaded';
      });
      shards.set(path, entry);
    }
    return entry.promise;
  };
  const termShard = key => shard(termPath(key), () => window.gradedSearchTerms?.[key]);
  const textShard = number => shard(textPath(number), () => window.gradedSearchText?.[number]);
  const forgetFailures = () => { for (const [path, entry] of shards) if (entry.state === 'failed') shards.delete(path); };
  /* The key of the shard of terms a typed token is looked up in: a word's
     first two characters, or its only one, and any other character itself. */
  const keyOf = part => (wordy.test(part) ? Array.from(part).slice(0, 2).join('') : part);
  /* Where a typed token occurs: for each entry, 1 if in its statement and 2
     if in its prose, for a word where a word there begins with it, and for
     another character where the character is there. Undefined while its
     shard of terms is loading, and null if it failed. */
  const presences = new Map();
  const presence = part => {
    if (presences.has(part)) return presences.get(part);
    const key = keyOf(part), flags = new Uint8Array(rows.length);
    if (terms.has(key)) {
      const entry = shards.get(termPath(key));
      if (!entry || entry.state === 'loading') return undefined;
      if (entry.state === 'failed') return null;
      /* Entries are each the distance from the one before, from -1, or -n
         for the n that follow it. */
      const add = posting => posting && posting.forEach((steps, which) => {
        let last = -1;
        for (const step of steps) {
          if (step < 0) for (let count = 0; count < -step; count++) flags[++last] |= which + 1;
          else flags[last += step] |= which + 1;
        }
      });
      const bucket = entry.data;
      if (!wordy.test(part)) add(bucket[part]);
      else if (key === part && Array.from(part).length === 1) add(bucket['']);
      else for (const term in bucket) if (term.startsWith(part)) add(bucket[term]);
    }
    presences.set(part, flags);
    return flags;
  };
  /* An entry's statement and prose: undefined while its shard is not
     loaded, which is then noted as needed, and null if it failed. */
  const textOf = (index, needed) => {
    const number = Math.floor(index / perText), entry = shards.get(textPath(number));
    if (entry?.state === 'loaded') return entry.data[index % perText] || ['', ''];
    if (entry?.state === 'failed') return null;
    needed?.add(number);
    return undefined;
  };
  /* Whether a sequence of tokens occurs in an entry's statement (0) or
     prose (1). Where every token's shard of terms was read, an entry
     without them all is passed over, and a single token needs no text;
     otherwise the text is cut into tokens, once, and searched. A text not
     yet loaded is noted as needed, and one that failed as missing. */
  const occurs = (index, which, parts, sequence, context) => {
    if (context.flags) {
      if (!parts.every(part => context.flags.get(part)[index] & (which + 1))) return false;
      if (parts.length === 1) return true;
    }
    const text = textOf(index, context.needed);
    if (text === undefined) return false;
    if (text === null) { context.missing = true; return false; }
    return (tokens[2 * index + which] ??= spaced(text[which] || '')).includes(sequence);
  };
  const rank = { theorem: 0, theory: 1, proposition: 2, def: 3, fun: 3, data: 3, class: 3, locale: 3, corollary: 4, lemma: 5 };
  /* A word beginning with # selects a tag: #set, #set:key, or the start of
     either. Each other word must be found: in the name's last component
     (best), the whole name, a tag, the statement, the full documentation
     text, or, its tokens apart, in either. */
  const score = (index, words, tags, context) => {
    const [name, own] = lowered[index];
    for (const tag of tags) if (!own.some(candidate => candidate.startsWith(tag))) return null;
    const base = name.slice(name.lastIndexOf('.') + 1);
    let total = 0;
    for (const { word, parts, phrase: sequence } of words) {
      let match;
      if (base === word) match = 0;
      else if (base.startsWith(word)) match = 1;
      else if (base.includes(word)) match = 2;
      else if (name.includes(word)) match = 3;
      else if (own.some(tag => tag.includes(word))) match = 4;
      else if (occurs(index, 0, parts, sequence, context)) match = 5;
      else if (occurs(index, 1, parts, sequence, context)) match = 6;
      else if (parts.length > 1
               && parts.every(part => occurs(index, 0, [part], phrase([part]), context)
                                      || occurs(index, 1, [part], phrase([part]), context))) match = 7;
      else return null;
      total += match;
    }
    return (words.length ? (total / words.length) * 10 : 0) + (rank[rows[index][3]] ?? 6) + base.length / 1000;
  };
  const mark = (text, words) => {
    const lower = text.toLowerCase();
    const spans = [];
    for (const word of words) {
      let from = 0, at;
      while (word && (at = lower.indexOf(word, from)) >= 0) { spans.push([at, at + word.length]); from = at + word.length; }
    }
    spans.sort((a, b) => a[0] - b[0]);
    let html = '', cursor = 0;
    for (const [start, stop] of spans) {
      if (start < cursor) continue;
      html += `${escape(text.slice(cursor, start))}<mark>${escape(text.slice(start, stop))}</mark>`;
      cursor = stop;
    }
    return html + escape(text.slice(cursor));
  };
  /* A statement or prose with its matching tokens marked. */
  const markTokens = (text, pattern) => {
    if (!pattern) return escape(text);
    let html = '', cursor = 0;
    for (const found of text.matchAll(pattern)) {
      html += `${escape(text.slice(cursor, found.index))}<mark>${escape(found[0])}</mark>`;
      cursor = found.index + found[0].length;
    }
    return html + escape(text.slice(cursor));
  };
  /* A long text cut to a window around the first place a whole typed word
     occurs, or else its start. */
  const around = (text, pattern, width) => {
    if (text.length <= width) return text;
    const at = pattern ? text.search(pattern) : -1;
    const start = at < 0 ? 0 : Math.max(0, Math.round(at - width / 3));
    return (start > 0 ? '…' : '') + text.slice(start, start + width) + (start + width < text.length ? '…' : '');
  };
  const setActive = index => {
    const options = results.querySelectorAll('[role="option"]');
    if (!options.length) { input.removeAttribute('aria-activedescendant'); return; }
    active = (index + options.length) % options.length;
    options.forEach((option, position) => option.setAttribute('aria-selected', String(position === active)));
    input.setAttribute('aria-activedescendant', options[active].id);
    options[active].scrollIntoView({ block: 'nearest' });
  };
  /* What the search is waiting for, in place of any results or beneath them. */
  const waitingNote = (message, alone) => {
    if (alone) resultList.replaceChildren();
    searchStatus.innerHTML = `<p class="empty">${message}</p>`;
    results.hidden = false;
    input.setAttribute('aria-expanded', 'true');
  };
  /* Closing abandons any search under way, which would otherwise reopen the
     results when it finished. */
  const close = () => {
    following = null;
    generation++;
    abandonWaiting();
    results.hidden = true;
    input.setAttribute('aria-expanded', 'false');
    input.removeAttribute('aria-activedescendant');
  };
  const page = 50;
  let limit = page;
  /* Whether the list drawn answers what is typed, and, where Enter came
     first, what to do with the first result when it does. */
  let answered = false, following = null;
  const follow = (option, newTab) => {
    const { href } = option.querySelector('a');
    if (newTab) window.open(href, '_blank'); else location.href = href;
  };
  /* A query's results: its words looked up in their shards of terms, the
     texts read where a word's tokens must follow one another, and the
     matches scored; then shown, and shown again with their snippets once
     the texts of those shown are loaded. A query typed since abandons the
     work. Where a shard of terms cannot be loaded, the texts are read
     instead, so that a failure never hides a match. Texts are read in
     batches, the matches found so far shown between them, and only so many
     for one query; a search stopped there says so. */
  const textBatch = 64, textBudget = 640;
  let generation = 0;
  const render = async ({ keep = false } = {}) => {
    const mine = ++generation;
    abandonWaiting();
    const typed = input.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
    if (!typed.length) { close(); return; }
    const tags = typed.filter(word => word.startsWith('#')).map(word => word.slice(1));
    const words = typed.filter(word => !word.startsWith('#')).map(query);
    if (!rows) {
      if (failed) {
        resultList.replaceChildren();
        following = null;
        searchStatus.innerHTML = '<p class="empty">The search index could not be loaded.</p>';
        results.hidden = false;
        input.setAttribute('aria-expanded', 'true');
        input.removeAttribute('aria-activedescendant');
        announce('The search index could not be loaded');
        failed = false;
      } else {
        waitingNote('Loading the search index…', true);
        load().then(() => { if (mine === generation) render(); });
      }
      return;
    }
    const parts = [...new Set(words.flatMap(word => word.parts))];
    const loading = parts.filter(part => presence(part) === undefined);
    if (loading.length) {
      const note = setTimeout(() => { if (mine === generation) waitingNote('Searching…', false); }, 150);
      await Promise.all(loading.map(part => termShard(keyOf(part))));
      clearTimeout(note);
      if (mine !== generation) return;
    }
    const flags = new Map(parts.map(part => [part, presence(part)]));
    const context = { flags, needed: new Set(), missing: false, searching: false, stopped: false };
    if (parts.some(part => flags.get(part) === null)) context.flags = null;
    const scored = () => {
      const found = [];
      for (let index = 0; index < rows.length; index++) {
        const value = score(index, words, tags, context);
        if (value !== null) found.push([value, index]);
      }
      return found.sort((a, b) => a[0] - b[0]);
    };
    const shownOf = found => found.slice(0, limit).map(entry => entry[1]);
    let found = scored();
    for (let read = 0; context.needed.size; ) {
      if (read >= textBudget) { context.stopped = true; break; }
      if (read) { context.searching = true; draw(words, tags, found, shownOf(found), context, true); }
      const batch = [...context.needed].slice(0, Math.min(textBatch, textBudget - read));
      await Promise.all(batch.map(textShard));
      if (mine !== generation) return;
      read += batch.length;
      context.needed = new Set();
      found = scored();
    }
    context.searching = false;
    const shown = shownOf(found);
    draw(words, tags, found, shown, context, keep);
    const snippets = [...new Set(shown.map(index => Math.floor(index / perText)))].filter(number => !shards.has(textPath(number)));
    if (snippets.length) {
      await Promise.all(snippets.map(textShard));
      if (mine === generation) draw(words, tags, found, shown, context, true);
    }
  };
  const draw = (words, tags, found, shown, context, keep) => {
    const plain = words.map(word => word.word), { whole, marked } = occurrences(words);
    const unshown = shown.some(index => textOf(index) === null);
    const failure = context.missing ? 'Some statements and documentation could not be loaded, so they were not searched.'
      : unshown ? 'Some statements and documentation could not be loaded, so they are not shown.' : '';
    const progress = context.searching ? 'Still reading statements and documentation…'
      : context.stopped ? 'Only part of the library\'s statements and documentation was read for this query. Type more to narrow it.' : '';
    resultList.innerHTML = shown.map((index, position) => {
      const row = rows[index];
      const dot = row[1].lastIndexOf('.');
      const qualifier = row[1].slice(0, dot + 1), base = row[1].slice(dot + 1);
      const text = textOf(index) || [];
      const statement = text[0] ? `<span class="statement">${markTokens(around(text[0], whole, 140), marked)}</span>` : '';
      const gloss = text[1] ? `<span class="gloss">${markTokens(around(text[1], whole, 160), marked)}</span>` : '';
      const own = row[4] || [];
      const grades = (row[5] || []).map(grade => {
        const [classes, words] = window.gradedGrades?.[grade] || ['grade', ''];
        const title = escape(`Grade ${grade}${words ? `: ${words}` : ''}`);
        return `<span class="${escape(classes)}" title="${title}" aria-label="${title}">${escape(grade)}</span>`;
      }).join('');
      const badges = own.length || grades
        ? `<span class="tags">${grades}${own.map(tag => `<span class="tag">#${mark(tag, plain.concat(tags))}</span>`).join('')}</span>` : '';
      return `<li role="option" id="graded-result-${position}" aria-selected="false"><a href="${escape(row[2])}" tabindex="-1">`
        + `<span class="kind">${escape(row[3])}</span><span class="name"><span class="qualifier">${mark(qualifier, plain)}</span><b>${mark(base, plain)}</b></span>${badges}`
        + `${statement}${gloss}</a></li>`;
    }).join('') + (found.length > limit ? '<li role="option" id="graded-result-more" class="more" aria-selected="false" aria-label="Show more matches, ' + (found.length - limit) + ' remaining">Show more</li>' : '');
    searchStatus.innerHTML = shown.length
      ? (found.length > limit ? `<p class="count">The first ${limit} of ${found.length} matches</p>` : '')
        + (failure ? `<p class="count">${failure}</p>` : '') + (progress ? `<p class="count">${progress}</p>` : '')
      : `<p class="empty">No declaration matches.${failure ? ` ${failure}` : ''}${progress ? ` ${progress}` : ''}</p>`;
    results.hidden = false;
    input.setAttribute('aria-expanded', 'true');
    setActive(keep ? active : 0);
    if (!context.searching) {
      answered = true;
      const first = shown.length ? results.querySelector('[role="option"]') : null;
      if (first && following) follow(first, following.newTab);
      following = null;
    }
    if (!keep || failure) announce((found.length ? `${found.length} match${found.length === 1 ? '' : 'es'}` : 'No matches') + (failure ? `. ${failure}` : ''));
  };
  if (input && results) {
    let timer = 0;
    /* The index is fetched for a reader who means to search: not for a Tab
       that passes through the box. */
    input.addEventListener('pointerdown', load);
    input.addEventListener('focus', () => { if (input.value) render(); });
    input.addEventListener('input', () => { answered = false; following = null; limit = page; forgetFailures(); clearTimeout(timer); timer = setTimeout(render, rows ? 60 : 0); });
    const showMore = () => { limit += page; render({ keep: true }); };
    results.addEventListener('click', event => {
      if (!event.target.closest('.more')) return;
      showMore();
      input.focus();
    });
    input.addEventListener('keydown', event => {
      if (event.key === 'ArrowDown') { event.preventDefault(); if (results.hidden) render(); else setActive(active + 1); }
      else if (event.key === 'ArrowUp') { event.preventDefault(); setActive(active - 1); }
      else if (event.key === 'Enter') {
        const newTab = event.metaKey || event.ctrlKey;
        if (!answered && input.value.trim()) { event.preventDefault(); following = { newTab }; return; }
        const option = results.querySelectorAll('[role="option"]')[active];
        if (option && !results.hidden) {
          event.preventDefault();
          if (option.classList.contains('more')) showMore(); else follow(option, newTab);
        }
      } else if (event.key === 'Escape') {
        if (!results.hidden) { event.stopPropagation(); close(); } else { input.value = ''; input.blur(); }
      }
    });
    results.addEventListener('mousedown', event => event.preventDefault());
    input.addEventListener('blur', () => setTimeout(close, 150));
  }

  document.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
      dismiss();
      if (document.body.classList.contains('navigating')) { drawer(false); menu.focus(); }
    }
    if (input && event.key === '/' && !typing(document.activeElement) && !event.metaKey && !event.ctrlKey && !event.altKey) {
      event.preventDefault();
      load();
      input.focus();
      input.select();
    }
  });
})();
