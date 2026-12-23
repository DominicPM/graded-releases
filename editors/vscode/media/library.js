/* The Library view: search as you type among the facts visible where the
   Goals view is looking, each with its statement and its grade, and a way to
   put its name into the source. Only the count of what was found is
   announced, never the facts themselves. */
'use strict';
const { messages, vscode, send, element, insert, term, colours } = graded;
let state;
let timer;
const query = document.getElementById('query');
const pattern = document.getElementById('pattern');
const compatible = document.getElementById('compatible');
// VS Code makes the page again whenever the view is hidden and shown, so what
// was typed, and which search request was already applied, are kept for it.
const kept = vscode.getState() ?? {};
let prefilled = kept.prefilled;
query.value = kept.query ?? '';
pattern.value = kept.pattern ?? '';
compatible.checked = kept.compatible === true;
const remember = () => vscode.setState({ query: query.value, pattern: pattern.value, compatible: compatible.checked, prefilled });

/** Searches wait for a pause in typing; the extension cancels one still running. */
function search(delay = 250) {
  remember();
  clearTimeout(timer);
  timer = setTimeout(() => {
    if (!query.value.trim() && !pattern.value.trim()) { results(undefined); return; }
    send(messages.search, { query: query.value, pattern: pattern.value, compatibleOnly: compatible.checked });
  }, delay);
}

/** Tell a screen reader how many facts were found, once. */
const announce = text => graded.announce(document.getElementById('found'), text);

/** The result listed, as text, so that the same one is not listed again over the row the keyboard is on. */
let listed;

function results(result) {
  const box = document.getElementById('results');
  listed = JSON.stringify(result ?? null);
  box.replaceChildren();
  graded.hide();
  if (!result) { announce(''); return; }
  if (result.message) box.append(element('p', result.message, 'quiet'));
  if (!result.items) { announce(result.message || ''); return; }
  const count = result.complete === false ? `At least ${result.total} matching facts` : `${result.total} matching ${result.total === 1 ? 'fact' : 'facts'}`;
  announce(count);
  const summary = element('p', `${count}${result.total > result.items.length ? ` · showing the first ${result.items.length}; refine the search` : ''}`, 'quiet');
  if (result.items.length) {
    const hint = element('span', undefined, 'keys-hint');
    hint.append('  ·  ', element('kbd', '↑↓'), ' choose  ', element('kbd', 'Enter'), ' insert  ', element('kbd', '→'), ' names  ',
      element('kbd', '/'), ' search');
    summary.append(hint);
  }
  box.append(summary);
  for (const item of result.items) {
    const row = element('article', undefined, `fact-row${item.compatible === false ? ' incompatible' : ''}`);
    row.tabIndex = -1;
    const reference = item.reference || item.name;
    row.addEventListener('keydown', event => {
      // Keys pressed on one of the row's names are the name's.
      if (event.target !== row || event.metaKey || event.ctrlKey || event.altKey) return;
      const sibling = event.key === 'ArrowDown' ? row.nextElementSibling : event.key === 'ArrowUp' ? row.previousElementSibling : undefined;
      if (sibling?.classList.contains('fact-row')) { event.preventDefault(); sibling.focus(); sibling.scrollIntoView({ block: 'nearest' }); }
      else if (event.key === 'ArrowUp') { event.preventDefault(); query.focus(); }
      else if (event.key === 'Enter') { event.preventDefault(); send(messages.insertName, { name: reference }); }
    });
    const head = element('div', undefined, 'fact-head');
    const name = element('span', reference, `fact-name${item.local ? '' : ' entity'}`);
    if (!item.local) { name.dataset.kind = 'fact'; name.dataset.name = item.name; name.title = `${graded.mac ? 'Cmd' : 'Ctrl'}+click to open`; }
    head.append(name);
    if (item.local) head.append(element('span', 'local', 'chip'));
    head.append(element('span', item.grade.label, 'chip grade'));
    // Marked by its words and a sign as well as its colour.
    if (item.compatible === false) {
      const outside = element('span', '⚠︎ not within the goal’s allowance', 'chip warning');
      outside.title = `Its grade, ${item.grade.label}, is not within the goal’s grade allowance`;
      head.append(outside);
    }
    row.append(head);
    const statement = element('div', undefined, 'statement');
    statement.append(term(item.statement));
    row.append(statement);
    for (const hypothesis of item.hypotheses || []) {
      const line = element('div', undefined, 'statement quiet');
      line.append('assuming ', term(hypothesis));
      row.append(line);
    }
    row.append(insert(reference));
    box.append(row);
  }
}

function update(next) {
  state = next;
  colours(state.colours);
  // What is listed was found where it was asked for, which the cursor may since have left.
  const found = state.result?.at;
  document.getElementById('context').textContent = found && found !== state.at ? `Facts visible at ${found}; the cursor has since moved to ${state.at}`
    : state.at ? `Facts visible at ${state.at}` : 'Place the cursor in a checked theory to search the facts visible there.';
  if (state.prefilled && state.prefilled.serial !== prefilled) {
    prefilled = state.prefilled.serial;
    query.value = state.prefilled.query;
    pattern.value = '';
    query.focus();
    query.select();
    search(0);
  }
  if (JSON.stringify(state.result ?? null) !== listed) results(state.result);
}

for (const input of [query, pattern]) {
  input.addEventListener('input', () => search());
  input.addEventListener('keydown', event => {
    if (event.key !== 'ArrowDown') return;
    const first = document.querySelector('.fact-row');
    if (first) { event.preventDefault(); first.focus(); }
  });
}
document.addEventListener('keydown', event => {
  if (event.key === '/' && !event.target.matches?.('input')) { event.preventDefault(); query.focus(); query.select(); }
});
compatible.addEventListener('change', () => search(0));
document.getElementById('search').addEventListener('submit', event => { event.preventDefault(); search(0); });
window.addEventListener('message', event => { if (event.data?.type === messages.state) update(event.data); });
send(messages.ready);
