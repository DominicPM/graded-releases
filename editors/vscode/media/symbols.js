/* The Symbols view: a character viewer for mathematics. Categories in a rail,
   each a run of headed sections of keys showing the abbreviation that types
   them, the hovered or focused symbol described at the side, and a search
   over descriptions, Unicode names, abbreviations, code points and symbols.
   Everything is reachable from the keyboard: / searches, the arrow keys
   move, Enter inserts and returns to the theory, Shift+Enter inserts and
   stays. */
'use strict';
const { messages, vscode, send, element, button, colours } = graded;
let state;
let selected = vscode.getState()?.category ?? 'Logic';
let described;
const filter = document.getElementById('filter');
const rail = document.getElementById('rail');
const palette = document.getElementById('palette');
const detail = document.getElementById('detail');
const inScope = 'In scope';
/** Whether the extension has been asked for the notation in scope; it keeps the listing current from then on. */
let askedForScope = false;

/** How many keys a search shows at once. */
const shown = 600;
/** The palette, sent once when the page loads: each symbol's entry, and the categories of sections of symbols. */
let table;
let categories;
/** Where each symbol appears, as `Category › Section`, worked out once: the palette never changes. */
let homes;
const entry = symbol => table[symbol] && { symbol, ...table[symbol] };
const all = () => Object.keys(table).map(entry);
const members = category => [...new Set(category.sections.flatMap(({ symbols }) => symbols))];
const codePoints = symbol => [...symbol].map(character => `U+${character.codePointAt(0).toString(16).toUpperCase().padStart(4, '0')}`).join(' ');
const abbreviation = name => `\\${name}`;

/** Symbols matching a search, best first: the symbol or its code point, an
    exact abbreviation, then prefixes, then words of the description or the
    Unicode name, then any part of them. Several words must all match. */
function search(wanted) {
  const query = wanted.toLowerCase().replace(/^\\/, '');
  const point = /^(?:u\+)?([0-9a-f]{4,5})$/.exec(query)?.[1];
  const words = query.split(/\s+/).filter(Boolean);
  const rank = symbol => {
    if (symbol.symbol === wanted || (point && codePoints(symbol.symbol) === `U+${point.toUpperCase()}`)) return 0;
    const names = symbol.abbreviations.map(name => name.toLowerCase());
    const description = `${symbol.name} ${symbol.unicode}`.toLowerCase();
    if (names.includes(query)) return 1;
    if (names.some(name => name.startsWith(query))) return 2;
    const terms = description.split(/[ ,;+-]+/);
    if (words.every(word => terms.some(term => term.startsWith(word)))) return 3;
    if (names.some(name => name.includes(query)) || words.every(word => description.includes(word))) return 4;
    return undefined;
  };
  return all().map(symbol => ({ symbol, rank: rank(symbol) })).filter(({ rank }) => rank !== undefined)
    .sort((a, b) => a.rank - b.rank).map(({ symbol }) => symbol);
}

function askForScope() {
  if (askedForScope || state.notation) return;
  askedForScope = true;
  send(messages.notation);
}

function select(category) {
  selected = category;
  vscode.setState({ category });
  filter.value = '';
  if (category === inScope) askForScope();
  render();
}

function railView() {
  rail.replaceChildren();
  const recent = state.recent.length ? [{ category: 'Recent', sample: state.recent[0], count: state.recent.length }] : [];
  const entries = [...recent, ...categories.map(category => ({ category: category.category, sample: category.sections[0].symbols[0], count: members(category).length })),
    { category: inScope, sample: '≔', count: state.notation?.entries?.length }];
  for (const { category, sample, count } of entries) {
    const tab = element('button', undefined, 'tab');
    tab.type = 'button';
    tab.setAttribute('role', 'tab');
    tab.setAttribute('aria-controls', 'palette');
    const active = !filter.value && category === selected;
    tab.setAttribute('aria-selected', String(active));
    tab.tabIndex = active ? 0 : -1;
    tab.append(element('span', sample, 'sample'), element('span', category, 'label'));
    if (count !== undefined) tab.append(element('span', String(count), 'number'));
    tab.addEventListener('click', () => select(category));
    rail.append(tab);
  }
}

function describe(symbol) {
  if (!symbol || described === symbol) return;
  described = symbol;
  detail.replaceChildren();
  detail.append(element('div', symbol.symbol, 'large'), element('div', symbol.name, 'description'));
  const names = element('div', undefined, 'names');
  for (const name of symbol.abbreviations) names.append(element('kbd', abbreviation(name)));
  const places = element('div', undefined, 'quiet');
  for (const home of homes.get(symbol.symbol) ?? []) places.append(element('div', home));
  detail.append(names, element('div', `${codePoints(symbol.symbol)} ${symbol.unicode}`, 'quiet code'), places);
  const actions = element('div', undefined, 'actions');
  actions.append(button('Insert', () => insert(symbol)),
    button('Copy', () => navigator.clipboard?.writeText(symbol.symbol).catch(() => {}), false, 'Copy the symbol to the clipboard'));
  detail.append(actions);
}

/** Insert [symbol]; with Shift held the focus stays here, to insert another. */
function insert(symbol, stay = false) { send(messages.insert, { symbol: symbol.symbol, stay }); }

function key(symbol) {
  const node = element('button', undefined, 'key');
  node.type = 'button';
  node.tabIndex = -1;
  // The key shows the quickest abbreviation to type; the detail lists them all.
  const quickest = symbol.abbreviations.reduce((best, name) => (best === undefined || name.length < best.length ? name : best), undefined);
  node.append(element('span', symbol.symbol, 'glyph'), element('span', quickest ? abbreviation(quickest) : '', 'abbr'));
  node.setAttribute('aria-label', `${symbol.symbol}, ${symbol.name}${symbol.abbreviations.length ? `, typed as ${symbol.abbreviations.map(abbreviation).join(' or ')}` : ''}`);
  node.addEventListener('click', event => insert(symbol, event.shiftKey));
  node.addEventListener('keydown', event => {
    if (event.key === 'Enter' && event.shiftKey) { event.preventDefault(); insert(symbol, true); }
  });
  node.addEventListener('mouseenter', () => describe(symbol));
  node.addEventListener('focus', () => describe(symbol));
  return node;
}

function keys(symbols) {
  const grid = element('div', undefined, 'keys');
  for (const symbol of symbols) grid.append(key(symbol));
  return grid;
}

function notationView() {
  const box = element('div', undefined, 'scope-list');
  if (!state.notation) { box.append(element('p', 'Reading the notation in scope at the cursor…', 'quiet')); return box; }
  if (state.notation.message) { box.append(element('p', state.notation.message, 'quiet')); return box; }
  if (state.notation.failure) {
    const callout = element('div', undefined, 'callout error');
    const actions = element('div', undefined, 'actions');
    actions.append(button('Try again', () => send(messages.notation)), button('Show the output', () => send(messages.showOutput), false, 'Show the Graded output channel'));
    callout.append(element('p', `The notation in scope at ${state.notation.at} could not be read: ${state.notation.failure}.`), actions);
    box.append(callout);
    return box;
  }
  const wanted = filter.value.trim().toLowerCase();
  const entries = state.notation.entries.map((entry, index) => ({ entry, index }))
    .filter(({ entry }) => !wanted || entry.text.toLowerCase().includes(wanted) || entry.name.toLowerCase().includes(wanted));
  box.append(element('p', state.notation.stale
    ? `${entries.length} declarations of notation in scope at ${state.notation.at}, before the latest change; reading them again…`
    : `${entries.length} declarations of notation in scope at ${state.notation.at}. Choose one to open it.`, 'quiet'));
  for (const { entry, index } of entries.slice(0, 500)) {
    const row = element('button', undefined, 'notation-row');
    row.type = 'button';
    row.tabIndex = -1;
    row.disabled = !entry.location;
    row.title = entry.location ? `Open ${entry.name}` : `${entry.name} is part of the logic’s own syntax`;
    row.append(element('span', entry.text.split('\n')[0], 'source'), element('span', `${entry.kind} · ${entry.name}`, 'quiet'));
    row.addEventListener('click', () => send(messages.open, { index }));
    box.append(row);
  }
  return box;
}

/** Draw the view; [keep] leaves the symbol being described, as a new state from the extension does. */
function render(keep = false) {
  if (!table || !state) return;
  const firstShown = symbol => { if (!keep || !described) describe(symbol); };
  railView();
  palette.replaceChildren();
  const wanted = filter.value.trim();
  palette.setAttribute('aria-label', wanted ? 'Symbols found' : selected);
  if (wanted) {
    const found = search(wanted);
    const count = found.length > shown ? `The first ${shown} of ${found.length} symbols` : `${found.length} symbols`;
    palette.append(element('div', found.length ? count : 'No symbol matches. Try a word such as “subset”, “arrow” or “integral”, or a code point such as U+2200.', 'heading'));
    if (found.length) palette.append(keys(found.slice(0, shown)));
    firstShown(found[0]);
  } else if (selected === inScope) {
    palette.append(element('div', inScope, 'heading'), notationView());
  } else if (selected === 'Recent') {
    const symbols = state.recent.map(entry).filter(Boolean);
    palette.append(element('div', selected, 'heading'), keys(symbols));
    firstShown(symbols[0]);
  } else {
    const category = categories.find(({ category }) => category === selected);
    if (!category) { select(categories[0].category); return; }
    for (const { section, symbols } of category.sections) {
      palette.append(element('div', section, 'heading'), keys(symbols.map(entry)));
    }
    firstShown(entry(category.sections[0].symbols[0]));
  }
  const first = palette.querySelector('.key, .notation-row:not(:disabled)');
  if (first) first.tabIndex = 0;
}

/** The arrow keys move between keys by position, so rows follow the width of the view. */
function move(from, direction) {
  const items = [...palette.querySelectorAll('.key, .notation-row:not(:disabled)')];
  const index = items.indexOf(from);
  let target;
  if (direction === 'ArrowRight') target = items[index + 1];
  else if (direction === 'ArrowLeft') target = items[index - 1];
  else if (direction === 'Home') target = items[0];
  else if (direction === 'End') target = items.at(-1);
  else {
    // Keys of one row may sit a fraction of a pixel apart, as their glyphs
    // align on a shared baseline, so a row is the tops within this distance.
    const rowTolerance = 2;
    const box = from.getBoundingClientRect();
    const centre = rect => (rect.left + rect.right) / 2;
    const down = direction === 'ArrowDown';
    const candidates = items.filter(item => { const other = item.getBoundingClientRect(); return down ? other.top > box.top + rowTolerance : other.top < box.top - rowTolerance; });
    const row = down ? Math.min(...candidates.map(item => item.getBoundingClientRect().top)) : Math.max(...candidates.map(item => item.getBoundingClientRect().top));
    target = candidates.filter(item => Math.abs(item.getBoundingClientRect().top - row) < rowTolerance)
      .sort((a, b) => Math.abs(centre(a.getBoundingClientRect()) - centre(box)) - Math.abs(centre(b.getBoundingClientRect()) - centre(box)))[0];
  }
  if (!target) return;
  from.tabIndex = -1; target.tabIndex = 0; target.focus();
  target.scrollIntoView({ block: 'nearest' });
}

palette.addEventListener('keydown', event => {
  if (['ArrowRight', 'ArrowLeft', 'ArrowUp', 'ArrowDown', 'Home', 'End'].includes(event.key) && event.target.matches('.key, .notation-row')) {
    event.preventDefault(); move(event.target, event.key);
  }
});
rail.addEventListener('keydown', event => {
  if (!['ArrowUp', 'ArrowDown'].includes(event.key)) return;
  event.preventDefault();
  const tabs = [...rail.querySelectorAll('.tab')];
  const next = tabs[tabs.indexOf(document.activeElement) + (event.key === 'ArrowDown' ? 1 : -1)];
  if (next) { next.click(); rail.querySelector('[aria-selected="true"]')?.focus(); }
});
filter.addEventListener('input', () => render());
filter.addEventListener('keydown', event => {
  if (event.key === 'Escape') { filter.value = ''; render(); }
  if (event.key === 'ArrowDown' || event.key === 'Enter') {
    const first = palette.querySelector('.key, .notation-row:not(:disabled)');
    if (event.key === 'Enter' && first?.classList.contains('key')) { event.preventDefault(); first.click(); }
    else if (first) { event.preventDefault(); first.focus(); }
  }
});
document.addEventListener('keydown', event => {
  if (event.key === '/' && document.activeElement !== filter) { event.preventDefault(); filter.focus(); filter.select(); }
});

/** Take the palette, which comes once, before the first state. */
function receivePalette(message) {
  table = message.symbols;
  categories = message.categories;
  homes = new Map();
  for (const { category, sections } of categories)
    for (const { section, symbols } of sections)
      for (const symbol of symbols) homes.set(symbol, [...(homes.get(symbol) ?? []), `${category} › ${section}`]);
  render();
}

function update(next) {
  const notationArrived = !state?.notation && next.notation;
  const same = !!state && JSON.stringify([state.recent, state.notation]) === JSON.stringify([next.recent, next.notation]);
  state = next;
  colours(state.colours);
  if (same) return;
  if (!state.recent.length && selected === 'Recent') selected = 'Logic';
  // A page VS Code has made again opens on the category it was showing.
  if (selected === inScope) askForScope();
  // Re-rendering moves the keyboard focus; keep it where it was unless the content changed.
  const focused = palette.contains(document.activeElement) ? document.activeElement.getAttribute('aria-label') : undefined;
  render(true);
  if (focused) [...palette.querySelectorAll('.key')].find(node => node.getAttribute('aria-label') === focused)?.focus();
  if (notationArrived && selected === inScope) render();
}

window.addEventListener('message', event => {
  if (event.data?.type === messages.palette) receivePalette(event.data);
  else if (event.data?.type === messages.state) update(event.data);
});
send(messages.ready);
