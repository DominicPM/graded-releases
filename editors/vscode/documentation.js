'use strict';

/**
 * Documentation from the server, made ready to show: hover and completion
 * Markdown for the editor, and HTML for a view's tooltip.
 */
const path = require('node:path');
const { Worker } = require('node:worker_threads');
const { validTerm } = require('./proof-model');
const { declaration, rewrite } = require('./hover-markdown');

/** How many typeset formulas are kept, each for its formula, mode, colour and size. */
const cacheLimit = 256;

/**
 * TeX typeset for hover Markdown on a thread of its own, since MathJax is a
 * bundle of about twelve megabytes that would otherwise block the extension
 * host, which other extensions share, as it loads. The thread starts with
 * the first formula, or with [prepare], and ends with [dispose]. Rendering
 * resolves to a `data:` image URI, or `null` for TeX that is invalid or that
 * the thread cannot typeset; if the thread fails, what it owed is `null`.
 * [createWorker] starts the thread; failures are told to [warn].
 */
function createTypesetter(warn, createWorker = () => new Worker(path.join(__dirname, 'maths-worker.js'))) {
  let worker;
  let sequence = 0;
  let disposed = false;
  const pending = new Map();
  const inflight = new Map();
  const cache = new Map();

  function failed(reason) {
    if (worker) { worker = undefined; if (!disposed) warn(`Mathematics typesetting: ${reason}`); }
    for (const [id, resolve] of [...pending]) { pending.delete(id); resolve(null); }
  }

  function start() {
    if (worker || disposed) return worker;
    const started = createWorker();
    worker = started;
    started.unref?.();
    started.on('message', ({ id, uri }) => { const resolve = pending.get(id); pending.delete(id); resolve?.(typeof uri === 'string' ? uri : null); });
    started.on('error', error => { if (worker === started) failed(error.message || String(error)); });
    started.on('exit', code => { if (worker === started) failed(`the typesetting thread exited with code ${code}`); });
    return started;
  }

  function render(tex, display, colour, exPixels) {
    const key = `${display ? 'display' : 'inline'}|${colour}|${exPixels}|${tex}`;
    if (cache.has(key)) {
      const value = cache.get(key);
      cache.delete(key);
      cache.set(key, value);
      return Promise.resolve(value);
    }
    if (inflight.has(key)) return inflight.get(key);
    const thread = start();
    if (!thread) return Promise.resolve(null);
    const id = ++sequence;
    const result = new Promise(resolve => { pending.set(id, resolve); }).then(uri => {
      inflight.delete(key);
      // A formula the thread could not answer for is tried again, not remembered.
      if (worker) {
        cache.set(key, uri);
        if (cache.size > cacheLimit) cache.delete(cache.keys().next().value);
      }
      return uri;
    });
    inflight.set(key, result);
    try { thread.postMessage({ id, tex, display, colour, exPixels }); } catch (error) { failed(error.message || String(error)); }
    return result;
  }

  return {
    render,
    /** Start the thread now, so that the first formula shown does not wait for it. */
    prepare() { start(); },
    dispose() {
      disposed = true;
      const ended = worker;
      worker = undefined;
      for (const [id, resolve] of [...pending]) { pending.delete(id); resolve(null); }
      ended?.terminate();
    }
  };
}

/**
 * What [vscode] needs to present documentation; rendering problems go to
 * [warn]; [foreground()] is the active theme's editor text colour, if known.
 */
function createDocumentation(vscode, warn, foreground = () => undefined, createWorker = undefined) {
  const typesetter = createTypesetter(warn, createWorker);
  /**
   * The text colour and size maths is typeset in, from the theme and editor:
   * the theme's own text colour, or, where its files cannot be read, the
   * default themes' colour for its kind.
   */
  function mathsStyle() {
    const colour = foreground()
      || { 1: '#1f1f1f', 2: '#cccccc', 3: '#ffffff', 4: '#000000' }[vscode.window.activeColorTheme.kind] || '#808080';
    // An ex, the unit MathJax measures in, is about half the font size.
    return { colour, exPixels: vscode.workspace.getConfiguration('editor').get('fontSize', 14) / 2 };
  }

  /**
   * Hover and completion Markdown from the server, once its mathematics is
   * typeset, in the theme's text colour and its references made into links
   * that open the declaration. Only that command may run from the result.
   */
  async function markdown(content, document, position) {
    if (typeof content?.value !== 'string') return content;
    const { colour, exPixels } = mathsStyle();
    const at = { line: position.line, character: position.character };
    const value = await rewrite(content.value, {
      maths: (tex, display) => typesetter.render(tex, display, colour, exPixels),
      link: (kind, name) => `command:graded.openEntity?${encodeURIComponent(JSON.stringify([
        { uri: document.uri.toString(), position: at, kind, name }]))}`
    });
    const markdown = new vscode.MarkdownString(value);
    markdown.isTrusted = { enabledCommands: ['graded.openEntity'] };
    markdown.supportHtml = false;
    return markdown;
  }

  /**
   * A declaration for a view's tooltip: its signature, which the view sets
   * as terms, and its documentation as HTML the view sanitises, with maths
   * typeset as images and references as graded-entity links, which the view
   * turns back into declaration requests, and the terms the server parsed
   * its inline code spans as, which the view sets in their place. Without VS
   * Code's Markdown renderer the view shows the Markdown as text.
   */
  async function html(value, kind, name, codeSpans) {
    const { signature, documentation: source } = declaration(value, kind, name);
    if (!source) return { signature };
    const { colour, exPixels } = mathsStyle();
    const markdown = await rewrite(source, {
      maths: (tex, display) => typesetter.render(tex, display, colour, exPixels),
      link: (kind, name) => `graded-entity:${kind}/${encodeURIComponent(name)}`
    });
    try {
      const rendered = await vscode.commands.executeCommand('markdown.api.render', markdown);
      if (typeof rendered === 'string') return { signature, html: rendered,
        codeSpans: Array.isArray(codeSpans) && codeSpans.every(entry => entry === null || validTerm(entry)) ? codeSpans : [] };
    } catch (error) { warn(`Documentation rendering: ${error.message || error}`); }
    return { signature, text: markdown };
  }

  return { markdown, html, prepare: typesetter.prepare, dispose: typesetter.dispose };
}

module.exports = { createDocumentation };
