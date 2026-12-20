// @ts-check
'use strict';

/**
 * The Symbols view: the palette of mathematical symbols, by category and
 * section, each with its description, Unicode name and the abbreviations that
 * type it, and the notation in scope at the cursor when asked for.
 */
const { View } = require('./webview');
const { palette } = require('../mathematical-symbols');
const { messages } = require('../media/protocol');

/** How many recently inserted symbols are kept. */
const recentLimit = 24;

class SymbolsView extends View {
  /**
   * [memory] is VS Code's global state, which keeps recent symbols between
   * sessions; [insert(symbol, stay)] inserts a symbol, keeping the focus in
   * the view if [stay]; [notation] fetches the notation in scope.
   */
  constructor(vscode, extensionUri, memory, insert, open, notation, report) {
    super(vscode, extensionUri, {
      title: 'Symbols', scripts: ['symbols.js'],
      body: `<div id="symbols"><nav id="rail" role="tablist" aria-label="Symbol categories" aria-orientation="vertical"></nav>
        <main id="board"><div id="find"><input id="filter" type="search" placeholder="Search by name or abbreviation" spellcheck="false" aria-label="Search symbols" aria-keyshortcuts="/" title="Search symbols (/)"></div>
        <div id="palette" role="tabpanel" aria-label="Symbols"></div></main>
        <aside id="detail" aria-label="Chosen symbol"></aside></div>`
    }, report);
    this.id = 'graded.symbols';
    this.memory = memory;
    this.insert = insert;
    this.open = open;
    this.fetchNotation = notation;
    this.notation = undefined;
    this.accept({
      [messages.insert]: async message => {
        if (typeof message.symbol === 'string' && message.symbol.length <= 16) await this.insert(message.symbol, message.stay === true);
      },
      [messages.open]: async message => {
        const entry = Number.isSafeInteger(message.index) ? this.notation?.entries?.[message.index] : undefined;
        if (entry?.location) await this.open(entry.location);
      },
      [messages.notation]: () => this.fetchNotation()
    });
  }

  get recent() { return this.memory.get('graded.recentSymbols', []); }

  state() { return { recent: this.recent, notation: this.notation }; }

  /** The palette never changes, so a page is sent it once, when it loads, and afterwards only what has changed. */
  ready() { this.post({ type: messages.palette, symbols: palette.symbols, categories: palette.categories }); this.publish(); }

  /** Remember an inserted symbol, most recent first. */
  async used(symbol) {
    await this.memory.update('graded.recentSymbols', [symbol, ...this.recent.filter(other => other !== symbol)].slice(0, recentLimit));
    this.publish();
  }

  /**
   * The checker, the text or the imported context has changed: a listing is
   * kept, marked stale, until the new one arrives, so that it does not vanish
   * at every keystroke; a message or failure is removed.
   */
  staleScope() {
    if (this.notation?.entries) {
      if (!this.notation.stale) { this.notation = { ...this.notation, stale: true }; this.publish(); }
    } else if (this.notation) { this.notation = undefined; this.publish(); }
  }

  /** The notation in scope at a place, from [graded/syntax], cited as [at]. */
  scope(at, entries) { this.notation = { at, entries }; this.publish(); }

  /** There is nowhere to read the notation in scope, for the reason [message]. */
  noScope(message) { this.notation = { message }; this.publish(); }

  /** The notation in scope at [at] could not be read, for the reason [failure]. */
  scopeFailed(at, failure) { this.notation = { at, failure }; this.publish(); }
}

module.exports = { SymbolsView };
