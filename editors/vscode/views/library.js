// @ts-check
'use strict';

/**
 * The Library view: facts visible at the displayed proof state, found by
 * name, by words in their statements or by the shape of their conclusions.
 */
const { View } = require('./webview');
const { messages } = require('../media/protocol');

class LibraryView extends View {
  /** [action] performs searches for the snapshot the Goals view displays. */
  constructor(vscode, extensionUri, action, report) {
    super(vscode, extensionUri, {
      title: 'Library', scripts: ['library.js'],
      body: `<form id="search" role="search"><input id="query" placeholder="Find a fact by name or words in its statement" maxlength="4096" spellcheck="false" aria-label="Query">
        <input id="pattern" placeholder="Conclusion pattern: free variables match subterms" maxlength="4096" spellcheck="false" aria-label="Conclusion pattern">
        <label class="check"><input id="compatible" type="checkbox"> within the goal’s grade allowance</label></form>
        <p id="context" class="quiet"></p><p id="found" class="visually-hidden" role="status" aria-live="polite"></p>
        <div id="results"></div>`
    }, report);
    this.id = 'graded.library';
    this.action = action;
    this.accept(Object.fromEntries([messages.search, messages.insertName, messages.entity, messages.documentation]
      .map(kind => [kind, message => this.action(kind, message)])));
  }

  state() { return { result: this.result, at: this.at, prefilled: this.prefilled }; }

  failed(error) {
    this.showResult({ message: String(error.message || error) });
    this.report(error);
  }

  /** Where searches are answered, as a citation. */
  context(at) {
    if (this.at === at) return;
    this.at = at; this.publish();
  }

  /** Start a search for [query], as Graded: Search Theorems does from the name at the cursor. The
      request is part of the state, numbered, so that a page still loading applies it once. */
  prefill(query) { this.prefilled = { serial: ++this.requests, query }; this.publish(); }

  clearResults() { this.result = undefined; this.prefill(''); }

}

module.exports = { LibraryView };
