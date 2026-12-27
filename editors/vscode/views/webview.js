// @ts-check
'use strict';

/**
 * What every Graded view shares: a page that runs only the extension's own
 * scripts, and a provider that re-renders from the extension's state whenever
 * VS Code shows the view again, so nothing is kept while it is hidden. The
 * page receives presentation data, never executable theorem content; the
 * extension host validates every action it asks for.
 *
 * A page and its view talk by messages whose [type] is one of the kinds in
 * media/protocol.js. Every page sends [ready] when it has loaded and
 * [showOutput] to open the output channel, and receives [state], the whole
 * presentation, which it renders only if changed. Each view accepts its own
 * kinds besides, from a table of handlers by kind; a message of any other
 * kind comes from a page out of step with its view, and is reported. Goals'
 * pages name the [revision] they rendered with every action, and the host
 * ignores an action from a superseded one.
 */
const crypto = require('node:crypto');
const { messages } = require('../media/protocol');
const schema = require('../media/protocol.json');

/** The scripts in media/ that every page runs, in order, before its own. */
const sharedScripts = Object.freeze(['protocol.js', 'proof-state.js', 'terms.js']);

/**
 * The protocol's schema as a page reads it, in the element graded-protocol,
 * from which protocol.js takes the checking states: a data block, which runs
 * nothing, with every [<] escaped so that no text in it can close the element.
 */
const protocolData = `<script type="application/json" id="graded-protocol">${JSON.stringify(schema).replace(/</g, '\\u003c')}</script>`;

/**
 * A message between a page and its view: its kind, and the fields that kind carries.
 * @typedef {{ type: string, [field: string]: any }} Message
 */

/**
 * What a view does with a message of one kind; it may return a promise.
 * @typedef {(message: Message) => unknown} Handler
 */

class View {
  /**
   * [page] names the view's [title], its [scripts] in media/ and its [body];
   * [report] reports a failure once, in one form.
   * @param {any} vscode
   * @param {any} extensionUri
   * @param {{ title: string, scripts: string[], body: string }} page
   * @param {(error: unknown) => void} report
   */
  constructor(vscode, extensionUri, page, report) {
    this.vscode = vscode;
    this.extensionUri = extensionUri;
    this.page = page;
    this.report = report;
    /** @type {string} The view's identifier, which each view sets. */
    this.id = '';
    /** @type {any} The VS Code view, once it has been shown. */
    this.view = undefined;
    /** @type {any} What the view reported last: a message or what was found. */
    this.result = undefined;
    this.colours = {};
    this.termFont = 'mathematical';
    this.requests = 0;
    /** @type {Record<string, Handler>} What the view does with each kind of message its page sends. */
    this.handlers = Object.create(null);
    this.accept({ [messages.ready]: () => this.ready(), [messages.showOutput]: () => this.showOutput() });
  }

  /**
   * Accept from the page the messages of the kinds [handlers] names.
   * @param {Record<string, Handler>} handlers
   */
  accept(handlers) { Object.assign(this.handlers, handlers); }

  /**
   * Act on [message] from the page by its kind, at once; what the action
   * goes on to do settles the promise returned, its failure reported. A
   * message of a kind the view does not accept is reported rather than
   * dropped.
   * @param {any} message
   * @returns {Promise<void>}
   */
  dispatch(message) {
    const type = message?.type;
    const handler = typeof type === 'string' ? this.handlers[type] : undefined;
    if (!handler) {
      this.report(new Error(`The ${this.page.title} view received a message of an unknown kind: ${JSON.stringify(type ?? message)}.`));
      return Promise.resolve();
    }
    try {
      return Promise.resolve(handler(message)).then(() => {}, error => this.failed(error));
    } catch (error) { this.failed(error); return Promise.resolve(); }
  }

  /** @param {any} view */
  resolveWebviewView(view) {
    const { vscode } = this;
    const media = vscode.Uri.joinPath(this.extensionUri, 'media');
    const webview = view.webview;
    webview.options = { enableScripts: true, localResourceRoots: [media] };
    const nonce = crypto.randomBytes(24).toString('base64');
    /** @param {string} name */
    const resource = name => webview.asWebviewUri(vscode.Uri.joinPath(media, name));
    webview.html = `<!doctype html><html lang="en"><head><meta charset="UTF-8">
      <meta name="viewport" content="width=device-width, initial-scale=1.0">
      <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${webview.cspSource}; font-src ${webview.cspSource}; img-src data:; script-src 'nonce-${nonce}';">
      <link rel="stylesheet" href="${resource('common.css')}"><title>${this.page.title}</title></head>
      <body>${this.page.body}<div id="tooltip" role="tooltip" hidden></div>
      ${protocolData}${[...sharedScripts, ...this.page.scripts].map(script => `<script nonce="${nonce}" src="${resource(script)}"></script>`).join('')}
      </body></html>`;
    this.view = view;
    view.onDidDispose(() => { if (this.view === view) this.view = undefined; });
    view.onDidChangeVisibility(() => { if (view.visible) this.publish(); });
    webview.onDidReceiveMessage(message => { this.dispatch(message); });
    this.publish();
  }

  get visible() { return !!this.view?.visible; }

  /** Show the view in its panel; VS Code creates it first if it has never been shown. */
  async reveal(preserveFocus = true) {
    if (this.view) { this.view.show(preserveFocus); return; }
    await this.vscode.commands.executeCommand(`${this.id}.focus`);
    if (preserveFocus) await this.vscode.commands.executeCommand('workbench.action.focusActiveEditorGroup');
  }

  /** @param {Message} message */
  post(message) { this.view?.webview.postMessage(message); }

  /** Send the whole presentation state; the page renders only what changed. */
  publish() { this.post({ type: messages.state, colours: this.colours, termFont: this.termFont, ...this.state() }); }

  /**
   * Show [result], a [message] or what was found, in place of what the view reported last.
   * @param {any} result
   */
  showResult(result) { this.result = result; this.publish(); }

  /**
   * Answer the page's request [id] for a tooltip's documentation with [html], or none.
   * @param {number} id
   * @param {string | undefined} html
   */
  documentation(id, html) { this.post({ type: messages.documentation, id, html }); }

  /** A newly loaded page is listening: send it what it shows. */
  ready() { this.publish(); }

  /** Show where failures are reported in full; the extension supplies its output channel. */
  showOutput() {}

  /** @param {any} error */
  failed(error) { this.report(error); }

  /** @returns {object} What the page shows, apart from the colours and the face for terms. */
  state() { return {}; }
}

module.exports = { View, sharedScripts };
