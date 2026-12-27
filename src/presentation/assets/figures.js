'use strict';

/* Classic scripts deliberately support both HTTP and file://. Each factory is
   loaded once and mounted separately; only reviewed diagram code is executed. */
(function () {
  const definitions = new Map(), scripts = new Map(), libraries = new Map();
  const allowed = /^assets\/diagrams\/(?:[A-Za-z0-9_-][A-Za-z0-9_.-]*\/)*[A-Za-z0-9_-][A-Za-z0-9_.-]*\.js$/;
  let serial = 0;
  window.GradedDiagrams = Object.freeze({
    define(script, factory) {
      const key = script && script.dataset.gradedFigure;
      if (!key || definitions.has(key) || typeof factory.mount !== 'function'
          || !Array.isArray(factory.libraries) || factory.libraries.some(name => !['jsxgraph', 'anime'].includes(name))) {
        throw new Error('Invalid or duplicate figure registration');
      }
      definitions.set(key, factory);
    }
  });

  const loadScript = (path, key) => new Promise((resolve, reject) => {
    const script = document.createElement('script');
    script.src = path;
    if (key) script.dataset.gradedFigure = key;
    script.onload = () => resolve();
    script.onerror = () => reject(new Error(`Cannot load ${path}`));
    document.head.appendChild(script);
  });
  const loadLibrary = name => {
    if (!libraries.has(name)) libraries.set(name, (async () => {
      if (name === 'jsxgraph') {
        const css = document.createElement('link');
        css.rel = 'stylesheet'; css.href = 'assets/jsxgraph/jsxgraph.css';
        const styled = new Promise((resolve, reject) => {
          css.onload = resolve; css.onerror = () => reject(new Error('Cannot load JSXGraph styles'));
        });
        document.head.appendChild(css);
        await Promise.all([styled, loadScript('assets/jsxgraph/jsxgraphcore.js')]);
        if (!window.JXG) throw new Error('JSXGraph did not initialize');
        return window.JXG;
      }
      await loadScript('assets/anime/anime.umd.min.js');
      if (!window.anime) throw new Error('Anime.js did not initialize');
      return window.anime;
    })());
    return libraries.get(name);
  };
  const loadFactory = path => {
    if (!scripts.has(path)) scripts.set(path, (async () => {
      if (!allowed.test(path) || path.split('/').some(part => part === '..' || part === '.')) throw new Error('Invalid figure path');
      await loadScript(path, path);
      const factory = definitions.get(path);
      if (!factory) throw new Error(`${path} did not register a figure`);
      const dependencies = await Promise.all(factory.libraries.map(loadLibrary));
      return { factory, dependencies: Object.fromEntries(factory.libraries.map((name, i) => [name, dependencies[i]])) };
    })());
    return scripts.get(path);
  };
  const reduce = window.matchMedia('(prefers-reduced-motion: reduce)');
  const scheme = window.matchMedia('(prefers-color-scheme: dark)');
  /* Without light-dark() the style sheet shows the light scheme alone. */
  const schemes = typeof CSS !== 'undefined' && CSS.supports('color', 'light-dark(#000, #fff)');
  const theme = () => !schemes ? 'light' : document.documentElement.dataset.theme || (scheme.matches ? 'dark' : 'light');
  const colours = Object.freeze({ ink: 'var(--ink)', muted: 'var(--muted)', blue: 'var(--figure-blue)',
    red: 'var(--figure-red)', green: 'var(--figure-green)', amber: 'var(--figure-amber)', violet: 'var(--figure-violet)',
    background: 'var(--card)' });
  const instances = new Set();
  const element = (tag, parent, text) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (parent) parent.appendChild(node);
    return node;
  };
  const visible = item => item.near && item.host.getClientRects().length > 0 && !document.hidden;
  const notify = item => {
    if (!visible(item)) item.pause();
    try { item.instance?.setTheme?.(theme()); }
    catch (error) { console.warn('Graded figure theme update:', error); }
  };

  async function mount(item) {
    if (item.started || item.destroyed) return;
    item.started = true;
    const { host } = item, root = host.querySelector('.figure-stage'), preview = host.querySelector('.figure-preview');
    const cleanups = [], boards = [];
    let controls = null, parameters = null;
    const controlArea = () => {
      if (!controls) { controls = element('div', root); controls.className = 'figure-controls'; }
      return controls;
    };
    const paintRange = input => {
      const progress = 100 * (Number(input.value) - Number(input.min)) / (Number(input.max) - Number(input.min));
      input.style.setProperty('--range-progress', `${progress}%`);
    };
    let destroyed = false;
    const onCleanup = cleanup => { if (destroyed) cleanup(); else cleanups.push(cleanup); };
    item.pause = () => {};
    item.dispose = () => {
      if (destroyed) return;
      destroyed = true; item.destroyed = true;
      try { item.instance?.dispose(); }
      catch (error) { console.warn('Graded figure cleanup:', error); }
      finally {
        for (const cleanup of cleanups.reverse()) { try { cleanup(); } catch (_) { /* release remaining resources */ } }
        cleanups.length = 0;
        root.replaceChildren(); root.hidden = true; preview.removeAttribute('hidden');
        instances.delete(item);
      }
    };
    const listen = (target, event, handler) => {
      target.addEventListener(event, handler);
      onCleanup(() => target.removeEventListener(event, handler));
    };
    try {
      const { factory, dependencies } = await loadFactory(host.dataset.script);
      if (document.fonts) await document.fonts.ready;
      if (destroyed) return;
      root.hidden = false;
      const context = {
        root, colours, ...dependencies,
        get theme() { return theme(); },
        get reducedMotion() { return reduce.matches; },
        onCleanup,
        listen,
        text(text) {
          const node = element('p', root, text); node.className = 'figure-explanation';
          if (controls) root.insertBefore(node, controls);
          return node;
        },
        createBoard(options) {
          if (destroyed) throw new Error('Figure was disposed while mounting');
          if (!dependencies.jsxgraph) throw new Error('Declare the jsxgraph library before creating a board');
          const container = element('div', root);
          container.id = `graded-figure-${++serial}`; container.className = 'figure-board jxgbox';
          container.setAttribute('role', 'group'); container.setAttribute('aria-label', preview.getAttribute('aria-label') || preview.alt);
          const description = preview.getAttribute('aria-describedby');
          if (description) container.setAttribute('aria-describedby', description);
          const board = dependencies.jsxgraph.JSXGraph.initBoard(container.id, {
            renderer: 'svg', title: preview.getAttribute('aria-label') || preview.alt, axis: false, grid: false, keepaspectratio: false, showCopyright: false, showNavigation: false, resize: { enabled: false },
            pan: { enabled: false }, zoom: { enabled: false, wheel: false },
            text: { display: 'internal', strokeColor: colours.ink, fontSize: 14, cssStyle: 'font-family: var(--serif)', highlightCssStyle: 'font-family: var(--serif)' },
            point: { size: 3, strokeWidth: 1.5, highlightStrokeColor: colours.ink, highlightFillColor: colours.background },
            line: { strokeWidth: 1.8, highlight: false },
            curve: { strokeWidth: 1.8, highlight: false },
            infobox: { strokeColor: colours.ink, cssStyle: 'font-family: var(--serif); color: var(--ink); background: var(--card); border: 1px solid var(--rule); border-radius: 4px; padding: 2px 5px;' },
            label: { strokeColor: colours.ink, highlightStrokeColor: colours.ink },
            ...options
          });
          boards.push(board);
          onCleanup(() => dependencies.jsxgraph.JSXGraph.freeBoard(board));
          if (typeof ResizeObserver !== 'undefined') {
            const observer = new ResizeObserver(() => {
              if (container.clientWidth && container.clientHeight) {
                const box = board.getBoundingBox();
                board.resizeContainer(container.clientWidth, container.clientHeight, true);
                board.setBoundingBox(box, options.keepaspectratio ?? false);
              }
            });
            observer.observe(container); onCleanup(() => observer.disconnect());
          }
          return board;
        },
        slider(label, min, max, step, initial, changed) {
          if (!parameters) { parameters = element('div', controlArea()); parameters.className = 'figure-parameters'; }
          const wrapper = element('label', parameters); wrapper.className = 'figure-slider';
          element('span', wrapper, label);
          const input = element('input', wrapper); input.type = 'range';
          Object.assign(input, { min: String(min), max: String(max), step: String(step), value: String(initial) });
          const output = element('output', wrapper, String(initial));
          paintRange(input);
          listen(input, 'input', () => { item.pause(); output.value = input.value; paintRange(input); changed(Number(input.value)); });
          return { input, set(value) { input.value = String(value); output.value = String(value); paintRange(input); } };
        },
        // Timeline parameters must have autoplay:false. Seeking under reduced
        // motion still gives access to every mathematical state. While the
        // animation plays, the figure is busy, so that its status regions
        // announce the state it stops in rather than every frame.
        playback(timeline, { steps = 10 } = {}) {
          if (!Number.isInteger(steps) || steps <= 0) throw new Error('Playback steps must be a positive integer');
          if (!dependencies.anime) throw new Error('Declare the anime library before using playback');
          timeline.pause();
          const controls = element('div', controlArea()); controls.className = 'figure-playback';
          controls.setAttribute('role', 'group'); controls.setAttribute('aria-label', 'Animation controls');
          const play = element('button', controls, 'Play'); play.type = 'button'; play.className = 'button figure-play';
          const reset = element('button', controls, 'Reset'); reset.type = 'button'; reset.className = 'button figure-reset'; reset.setAttribute('aria-label', 'Reset animation');
          const scrub = element('input', controls); scrub.type = 'range'; scrub.min = '0'; scrub.max = '1'; scrub.step = '0.001'; scrub.value = '0';
          scrub.setAttribute('aria-label', 'Animation progress'); paintRange(scrub);
          const stop = () => {
            if (!timeline.paused) timeline.pause();
            root.removeAttribute('aria-busy');
            const label = reduce.matches ? 'Step' : 'Play';
            if (play.textContent !== label) play.textContent = label;
            play.setAttribute('aria-label', reduce.matches ? 'Advance animation one step' : 'Play animation');
            play.setAttribute('aria-pressed', 'false');
          };
          const sync = () => { scrub.value = String(timeline.duration ? timeline.currentTime / timeline.duration : 0); paintRange(scrub); };
          let rendered = 0;
          const originalRender = timeline.onRender, originalComplete = timeline.onComplete;
          timeline.onRender = self => { rendered++; originalRender?.(self); sync(); };
          const seek = time => {
            const before = rendered;
            timeline.seek(time);
            // Anime.js may omit onRender at time zero. Always redraw the
            // mathematical state after an explicit reset or seek.
            if (rendered === before) originalRender?.(timeline);
            sync();
          };
          timeline.onComplete = self => { originalComplete?.(self); stop(); };
          listen(play, 'click', () => {
            if (!timeline.paused) return stop();
            if (reduce.matches) { seek(Math.min(timeline.duration, timeline.currentTime + timeline.duration / steps)); return; }
            if (timeline.completed) seek(0);
            root.setAttribute('aria-busy', 'true');
            timeline.play(); play.textContent = 'Pause'; play.setAttribute('aria-label', 'Pause animation'); play.setAttribute('aria-pressed', 'true');
          });
          listen(reset, 'click', () => { stop(); seek(0); });
          listen(scrub, 'input', () => { stop(); seek(Number(scrub.value) * timeline.duration); });
          item.pause = stop;
          const motion = () => { stop(); play.textContent = reduce.matches ? 'Step' : 'Play'; };
          listen(reduce, 'change', motion); motion();
          onCleanup(() => timeline.revert());
          return { pause: stop, sync };
        }
      };
      item.instance = await factory.mount(context);
      if (!item.instance || typeof item.instance.dispose !== 'function') throw new Error('Figure mount must return dispose()');
      if (destroyed) { item.instance.dispose(); return; }
      for (const board of boards) board.fullUpdate();
      preview.setAttribute('hidden', ''); host.classList.add('figure-ready');
      notify(item);
    } catch (error) {
      item.dispose();
      host.classList.add('figure-failed');
      element('p', host, 'Interactive figure unavailable; the static illustration is shown.').className = 'figure-error';
      console.warn('Graded figure:', host.dataset.script, error);
    }
  }

  /* A page without interactive figures watches nothing. */
  if (!document.querySelector('.interactive-figure')) return;
  const items = [...document.querySelectorAll('.interactive-figure')].map(host => {
    const item = { host, near: false, started: false, destroyed: false, pause() {}, dispose() {} };
    instances.add(item); return item;
  });
  const check = () => {
    for (const item of instances) {
      if (!item.host.isConnected) { item.dispose(); instances.delete(item); continue; }
      if (visible(item) && !item.started) void mount(item);
      if (!visible(item)) item.pause();
    }
  };
  if (typeof IntersectionObserver !== 'undefined') {
    const byHost = new Map(items.map(item => [item.host, item]));
    const observer = new IntersectionObserver(entries => {
      for (const entry of entries) { const item = byHost.get(entry.target); item.near = entry.isIntersecting; }
      check();
    }, { rootMargin: '150px' });
    for (const item of items) observer.observe(item.host);
    window.addEventListener('pagehide', () => observer.disconnect(), { once: true });
    window.addEventListener('pageshow', () => { for (const item of instances) observer.observe(item.host); });
  } else { for (const item of items) item.near = true; }
  const changes = new MutationObserver(check);
  changes.observe(document.body, { attributes: true, attributeFilter: ['hidden', 'open'], childList: true, subtree: true });
  const themes = new MutationObserver(() => { for (const item of instances) notify(item); });
  themes.observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  scheme.addEventListener('change', () => { for (const item of instances) notify(item); });
  document.addEventListener('visibilitychange', check);
  window.addEventListener('pagehide', event => {
    for (const item of [...instances]) { if (event.persisted) item.pause(); else item.dispose(); }
    if (!event.persisted) { changes.disconnect(); themes.disconnect(); }
  });
  check();
})();
