'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { Progress, importsDetail, summary } = require('../progress');
const { CheckingModel, shift, regions } = require('../checking-model');

const command = (start, end, state) => ({ range: { start: { line: start, character: 0 }, end: { line: end, character: 4 } }, state });
const at = (line, character = 0) => ({ line, character });

test('an edit leaves the commands before it and makes the rest pending, moved by the lines it adds', () => {
  const commands = [command(0, 1, 'checked'), command(3, 5, 'checked'), command(7, 9, 'checking')];
  const inserted = shift(commands, [{ range: { start: at(4), end: at(4) }, text: 'a\nb\n' }]);
  assert.deepEqual(inserted.map(({ range, state }) => [range.start.line, range.end.line, state]),
    [[0, 1, 'checked'], [3, 7, 'pending'], [9, 11, 'pending']]);
  const deleted = shift(commands, [{ range: { start: at(6), end: at(7) }, text: '' }]);
  assert.deepEqual(deleted.map(({ range, state }) => [range.start.line, range.end.line, state]),
    [[0, 1, 'checked'], [3, 5, 'checked'], [7, 8, 'pending']]);
});

test('the status bar counts checked commands and names where checking failed', () => {
  const commands = [command(0, 1, 'checked'), command(3, 5, 'checking'), command(7, 9, 'pending')];
  assert.equal(summary('checking', commands), '$(sync~spin) Graded: 1/3');
  assert.equal(summary('checking', undefined), '$(sync~spin) Graded: checking');
  assert.equal(summary('failed', [command(0, 1, 'checked'), command(3, 5, 'failed')]), '$(error) Graded: failed at line 4');
  assert.equal(summary('failed', undefined), '$(error) Graded: errors');
  assert.equal(summary('checked', commands), '$(check) Graded');
  assert.equal(summary('paused'), '$(debug-pause) Graded: paused');
});

test('the status bar says what a waiting document waits for', () => {
  const commands = [command(0, 1, 'pending')];
  assert.equal(summary('pending', commands, undefined, { queuedBehind: 'file:///work/Lib/Big%20Theory.grd' }),
    '$(clock) Graded: waiting for Big Theory.grd');
  assert.equal(summary('pending', commands), '$(clock) Graded: pending');
  assert.equal(summary('checking', commands, undefined, { imports: { checked: 3, total: 10 } }),
    '$(sync~spin) Graded: loading imports (3 of 10)');
  // Once every import has loaded, the document's own commands are counted.
  assert.equal(summary('checking', commands, undefined, { imports: { checked: 10, total: 10 } }), '$(sync~spin) Graded: 0/1');
});

test('while imports load, the status bar names the theory being checked, and its tooltip names them all', () => {
  const commands = [command(0, 1, 'pending')];
  const one = { checked: 81, total: 11288, current: ['Data.Tree.Rose'], more: 0 };
  assert.equal(summary('checking', commands, undefined, { imports: one }),
    '$(sync~spin) Graded: loading imports (81 of 11288) — Data.Tree.Rose');
  const several = { checked: 81, total: 11288, current: ['Data.Tree.Rose', 'Algebra.Groups.Basic', 'Sets.ZFC.Pairs.Basic'], more: 4 };
  assert.equal(summary('checking', commands, undefined, { imports: several }),
    '$(sync~spin) Graded: loading imports (81 of 11288) — Data.Tree.Rose +6');
  assert.equal(importsDetail('checking', { imports: several }), 'Loading imports: 81 of 11288 checked.\nChecking now:\n'
    + 'Data.Tree.Rose\nAlgebra.Groups.Basic\nSets.ZFC.Pairs.Basic\nand 4 more');
  // A document whose edit superseded its check waits while that check goes on loading its imports.
  assert.equal(summary('pending', commands, undefined, { imports: one }),
    '$(sync~spin) Graded: loading imports (81 of 11288) — Data.Tree.Rose');
  assert.equal(summary('pending', commands, undefined, { queuedBehind: 'file:///work/B.grd', imports: one }),
    '$(clock) Graded: waiting for B.grd');
  // Nothing is said of imports that have all loaded, or of a document that is not waiting for them.
  assert.equal(importsDetail('checking', { imports: { checked: 10, total: 10, current: [], more: 0 } }), undefined);
  assert.equal(importsDetail('checked', { imports: one }), undefined);
});

test('while imports are being found, the status bar says how many are read and names the latest', () => {
  const commands = [command(0, 1, 'pending')];
  const discovery = { read: 523, found: 1200, latest: 'Sets.ZFC.Pairs.Basic' };
  assert.equal(summary('checking', commands, undefined, { discovery }),
    '$(sync~spin) Graded: finding imports (523 of 1200 read) — Sets.ZFC.Pairs.Basic');
  assert.equal(importsDetail('checking', { discovery }),
    'Finding imports: 523 of the 1200 theories found so far read.\nRead last:\nSets.ZFC.Pairs.Basic');
  assert.equal(summary('pending', commands, undefined, { queuedBehind: 'file:///work/B.grd', discovery }),
    '$(clock) Graded: waiting for B.grd');
  assert.equal(importsDetail('checked', { discovery }), undefined);
});

test('a check whose status omits its imports keeps the tally it last gave, until its state changes', () => {
  const model = new CheckingModel();
  const uri = 'file:///w/A.grd';
  model.opened(uri, 1, 'd1');
  model.status({ uri, version: 1, generation: 1, state: 'checking',
    imports: { checked: 3, total: 10, current: ['Lib.Big', 7, ''], more: 1 } });
  assert.deepEqual(model.waiting(uri, 1).imports, { checked: 3, total: 10, current: ['Lib.Big'], more: 1 });
  model.status({ uri, version: 1, generation: 1, state: 'checking' });
  assert.deepEqual(model.waiting(uri, 1).imports, { checked: 3, total: 10, current: ['Lib.Big'], more: 1 });
  model.status({ uri, version: 1, generation: 1, state: 'checking', imports: { checked: 4, total: 10, current: ['Lib.Other'], more: 0 } });
  assert.deepEqual(model.waiting(uri, 1).imports.current, ['Lib.Other']);
  model.status({ uri, version: 1, generation: 1, state: 'checked' });
  assert.equal(model.waiting(uri, 1).imports, undefined);
});

test('a lemma running ahead is its own region, a verdict on nothing, until the ordered check decides it', () => {
  const model = new CheckingModel();
  const uri = 'file:///w/A.grd';
  model.opened(uri, 1, 'd1');
  model.status({ uri, version: 1, generation: 1, state: 'checking' });
  model.progress({ uri, version: 1, generation: 1, commands: [command(0, 1, 'checked'), command(3, 5, 'checking'), command(7, 8, 'ahead'), command(10, 11, 'pending')] });
  assert.deepEqual(model.regions(uri, 1, 12).map(({ state, start, end }) => [state, start, end]),
    [['checked', 0, 2], ['checking', 3, 6], ['ahead', 7, 9], ['pending', 10, 11]]);
  // Pausing stops the proofs ahead with the rest, and a server that goes away leaves them unchecked.
  model.status({ uri, version: 1, generation: 1, state: 'paused' });
  assert.deepEqual(model.regions(uri, 1, 12).map(({ state }) => state), ['checked', 'paused', 'paused', 'paused']);
  model.progress({ uri, version: 1, generation: 1, commands: [command(0, 1, 'checked'), command(3, 5, 'checking'), command(7, 8, 'ahead'), command(10, 11, 'pending')] });
  model.serverGone(() => true);
  assert.deepEqual(model.regions(uri, 1, 12).map(({ state }) => state), ['checked', 'stopped', 'stopped', 'stopped']);
});

test('a model rejects older generations and makes cached commands pending in a new one', () => {
  const model = new CheckingModel();
  const uri = 'file:///w/A.grd';
  model.opened(uri, 1, 'd1');
  model.status({ uri, version: 1, generation: 1, state: 'checking' });
  for (let i = 0; i < 5; ++i) model.progress({ uri, version: 1, generation: 1, commands: [command(0, 1, 'checked'), command(3, 5, 'checking')] });
  model.status({ uri, version: 1, generation: 1, state: 'checked' });
  assert.deepEqual(model.regions(uri, 1, 8).map(({ state, start, end }) => [state, start, end]), [['checked', 0, 2], ['checking', 3, 7]]);
  model.progress({ uri, version: 1, generation: 1, commands: [command(0, 1, 'checked'), command(3, 5, 'checked')] });
  assert.deepEqual(model.regions(uri, 1, 8).map(({ state }) => state), ['checked', 'checked']);
  assert.equal(model.fileState(uri), 'checked');
  model.status({ uri, version: 1, generation: 2, state: 'pending' });
  assert.deepEqual(model.regions(uri, 1, 8).map(({ state }) => state), ['pending', 'pending']);
  model.status({ uri, version: 1, generation: 1, state: 'failed' });
  model.progress({ uri, version: 1, generation: 1, commands: [command(0, 1, 'failed')] });
  assert.equal(model.fileState(uri), 'pending');
  assert.deepEqual(model.regions(uri, 1, 8).map(({ state }) => state), ['pending', 'pending']);
  // Without command states, a document's own state covers it.
  assert.deepEqual(regions({ version: 2, state: 'pending' }, 2, 4), [{ state: 'pending', start: 0, end: 3 }]);
  assert.deepEqual(regions({ version: 2, state: 'failed', commands: [], commandsVersion: 2 }, 2, 4), [{ state: 'failed', start: 0, end: 3 }]);
});

test('a new server session counts generations afresh, and its reports replace the old session\'s', () => {
  const model = new CheckingModel();
  const uri = 'file:///w/A.grd';
  model.opened(uri, 1, 'd1');
  model.status({ uri, version: 1, session: 1, generation: 500, state: 'checked' });
  model.progress({ uri, version: 1, session: 1, generation: 500, commands: [command(0, 3, 'checked'), command(5, 7, 'checked')] });
  model.edited(uri, 2, [{ range: { start: at(5), end: at(5) }, text: 'x' }]);
  model.status({ uri, version: 2, session: 2, generation: 3, state: 'checking' });
  model.progress({ uri, version: 2, session: 2, generation: 3, commands: [command(0, 3, 'checked'), command(5, 7, 'failed')] });
  model.status({ uri, version: 2, session: 2, generation: 3, state: 'failed' });
  assert.deepEqual(model.regions(uri, 2, 10).map(({ state }) => state), ['checked', 'failed']);
  assert.equal(model.fileState(uri), 'failed');
  // Within the new session, older generations are still refused.
  model.status({ uri, version: 2, session: 2, generation: 2, state: 'checked' });
  assert.equal(model.fileState(uri), 'failed');
});

/** File stamps under one checker, as the extension gives them; an undefined stamp is a missing file. */
const stamped = (stamps, checker = 'c1') => uri => stamps[uri] === undefined ? undefined : { checker, file: stamps[uri] };

test('theory states outlast a reload while their files and imports are unchanged, and are outdated after', () => {
  const model = new CheckingModel();
  model.report([{ uri: 'a', state: 'checked', imports: [] }, { uri: 'b', state: 'failed', imports: ['a'] },
    { uri: 'c', state: 'checked', imports: ['b'] }, { uri: 'd', state: 'checking', imports: [] }]);
  const stamps = { a: '1', b: '2', c: '3', d: '4' };
  const saved = JSON.parse(JSON.stringify(model.save(stamped(stamps))));
  assert.deepEqual(Object.keys(saved.theories).sort(), ['a', 'b', 'c']);
  stamps.b = '2*';
  const reloaded = new CheckingModel();
  reloaded.restore(saved, stamped(stamps));
  assert.equal(reloaded.fileState('a'), 'checked');
  assert.deepEqual([reloaded.fileState('b'), reloaded.theory('b').verdict, reloaded.theory('b').changed], ['outdated', 'failed', undefined]);
  assert.deepEqual([reloaded.fileState('c'), reloaded.theory('c').verdict, reloaded.theory('c').changed], ['outdated', 'checked', 'b']);
  // Outdated stays outdated across a further reload, whatever the stamps.
  const again = new CheckingModel();
  again.restore(JSON.parse(JSON.stringify(reloaded.save(stamped(stamps)))), stamped(stamps));
  assert.deepEqual([again.fileState('c'), again.theory('c').verdict, again.theory('c').changed], ['outdated', 'checked', 'b']);
  // Another checker's verdicts are not restored at all.
  const rebuilt = new CheckingModel();
  rebuilt.restore(saved, stamped(stamps, 'c2'));
  assert.equal(rebuilt.fileState('a'), undefined);
  assert.equal(rebuilt.fileState('c'), undefined);
});

test('saving again stamps and writes only the theories that changed since', () => {
  const model = new CheckingModel();
  const uris = Array.from({ length: 50 }, (_, index) => `t${index}`);
  model.report(uris.map(uri => ({ uri, state: 'checked', imports: [] })));
  let stamped = [];
  const stamp = uri => { stamped.push(uri); return { checker: 'c1', file: '1' }; };
  assert.equal(Object.keys(model.save(stamp).theories).length, 50);
  stamped = [];
  model.report([{ uri: 't3', state: 'failed', imports: [] }]);
  model.fileChanged('t7');
  const saved = model.save(stamp);
  assert.deepEqual(stamped.sort(), ['t3', 't7']);
  assert.equal(Object.keys(saved.theories).length, 50);
  assert.equal(saved.theories.t3.state, 'failed');
  // A restored state that still holds is not stamped again until it changes.
  const reloaded = new CheckingModel();
  reloaded.restore(JSON.parse(JSON.stringify(saved)), stamp);
  stamped = [];
  assert.equal(Object.keys(reloaded.save(stamp).theories).length, 50);
  assert.deepEqual(stamped, []);
});

test('a file changed on disk outdates the verdicts no server vouches for, and leaves the rest to the server', () => {
  const model = new CheckingModel();
  model.restore({ theories: { a: { state: 'checked', imports: [], checker: 'c1', stamp: '1' },
    b: { state: 'checked', imports: ['a'], checker: 'c1', stamp: '1' },
    c: { state: 'failed', imports: ['b'], checker: 'c1', stamp: '1' } } }, stamped({ a: '1', b: '1', c: '1' }));
  model.report([{ uri: 'confirmed', state: 'checked', imports: ['a'] }]);
  model.fileChanged('a');
  assert.deepEqual([model.fileState('a'), model.theory('a').verdict, model.theory('a').changed], ['outdated', 'checked', undefined]);
  assert.deepEqual([model.fileState('b'), model.theory('b').changed], ['outdated', 'a']);
  assert.deepEqual([model.fileState('c'), model.theory('c').verdict, model.theory('c').changed], ['outdated', 'failed', 'b']);
  assert.equal(model.fileState('confirmed'), 'checked', 'its server reports what follows for it');
  // Nothing a file change does is a state awaiting a server.
  assert.deepEqual(Object.keys(model.save(stamped({ a: '2', b: '1', c: '1', confirmed: '1' })).theories).sort(),
    ['a', 'b', 'c', 'confirmed']);
});

test('editing an open import invents no state for its importers, which the server alone revisits', () => {
  const model = new CheckingModel();
  model.restore({ theories: { a: { state: 'checked', imports: [], checker: 'c1', stamp: '1' },
    b: { state: 'checked', imports: ['a'], checker: 'c1', stamp: '1' } } }, stamped({ a: '1', b: '1' }));
  model.report([{ uri: 'c', state: 'checked', imports: ['a'] }]);
  model.opened('a', 1, 'text');
  model.edited('a', 2, [{ range: { start: at(0), end: at(0) }, text: 'x' }]);
  assert.equal(model.fileState('a'), 'pending');
  assert.equal(model.fileState('b'), 'checked');
  assert.equal(model.fileState('c'), 'checked');
  // The server checks the new text and outdates the importer it knows.
  model.status({ uri: 'a', version: 2, generation: 2, state: 'checked' });
  model.report([{ uri: 'a', state: 'checked', imports: [] }, { uri: 'c', state: 'outdated', verdict: 'checked', changed: 'a', imports: ['a'] }]);
  assert.deepEqual([model.fileState('c'), model.theory('c').verdict, model.theory('c').changed], ['outdated', 'checked', 'a']);
  // Closed unsaved, the buffer's verdict never described the file, and the server says what the file's is.
  model.closed('a');
  model.report([{ uri: 'a', state: 'outdated', verdict: 'checked', imports: [] }]);
  assert.equal(model.fileState('a'), 'outdated');
});

test('another checker discards every state of the files it serves, open or closed', () => {
  const model = new CheckingModel();
  model.report([{ uri: 'a/A', state: 'checked', imports: [] }, { uri: 'b/B', state: 'failed', imports: [] }]);
  model.opened('a/C', 1, 'text');
  model.status({ uri: 'a/C', version: 1, generation: 1, state: 'checked' });
  model.progress({ uri: 'a/C', version: 1, generation: 1, commands: [command(0, 1, 'checked')] });
  model.discard(uri => uri.startsWith('a/'));
  assert.equal(model.fileState('a/A'), undefined);
  assert.equal(model.fileState('a/C'), undefined);
  assert.deepEqual(model.regions('a/C', 1, 4), []);
  assert.equal(model.fileState('b/B'), 'failed');
  assert.deepEqual(Object.keys(model.save(() => ({ checker: 'c1', file: 'stamp' })).theories), ['b/B']);
});

test('a closed document keeps settled command states for its text', () => {
  const model = new CheckingModel();
  const uri = 'file:///w/A.grd';
  model.opened(uri, 3, 'd');
  model.status({ uri, version: 3, generation: 1, state: 'checked' });
  model.progress({ uri, version: 3, generation: 1, commands: [command(0, 1, 'checked')] });
  model.closed(uri);
  model.opened(uri, 1, 'other text');
  assert.deepEqual(model.regions(uri, 1, 4), []);
  model.progress({ uri, version: 1, generation: 2, commands: [command(0, 1, 'checked')] });
  model.status({ uri, version: 1, generation: 2, state: 'checked' });
  model.closed(uri);
  model.report([{ uri, state: 'checked', imports: [] }]);
  const stamp = () => ({ checker: 'c1', file: 'stamp' });
  const saved = model.save(stamp);
  const reloaded = new CheckingModel();
  reloaded.restore(saved, stamp);
  reloaded.opened(uri, 1, 'other text');
  assert.deepEqual(reloaded.regions(uri, 1, 4).map(({ state }) => state), ['checked']);
});

test('restored document verdicts require unchanged files throughout the import closure', () => {
  const model = new CheckingModel();
  model.report([{ uri: 'a', state: 'checked', imports: ['b'] },
    { uri: 'b', state: 'checked', imports: ['c'] }, { uri: 'c', state: 'checked', imports: [] }]);
  model.opened('a', 3, 'unchanged text');
  model.status({ uri: 'a', version: 3, state: 'checked' });
  model.progress({ uri: 'a', version: 3, commands: [command(0, 1, 'checked')] });
  const stamps = { a: '1', b: '2', c: '3' };
  const saved = JSON.parse(JSON.stringify(model.save(stamped(stamps))));
  const unchanged = new CheckingModel();
  unchanged.restore(saved, stamped(stamps));
  unchanged.opened('a', 1, 'unchanged text');
  assert.equal(unchanged.fileState('a'), 'checked');
  assert.deepEqual(unchanged.regions('a', 1, 4).map(({ state }) => state), ['checked']);
  for (const changes of [{ a: 'changed' }, { b: 'changed' }, { c: 'changed' }, { c: undefined }]) {
    const reloaded = new CheckingModel();
    reloaded.restore(saved, stamped({ ...stamps, ...changes }));
    reloaded.opened('a', 1, 'unchanged text');
    assert.equal(reloaded.fileState('a'), 'outdated');
    assert.deepEqual(reloaded.regions('a', 1, 4), []);
    assert.equal(reloaded.commands('a', 1), undefined);
  }
});

test('document verdicts without a saved import closure are not restored', () => {
  const model = new CheckingModel();
  model.restore({ documents: { a: { digest: 'text', state: 'checked', commands: [command(0, 1, 'checked')] } } },
    () => ({ checker: 'c1', file: 'stamp' }));
  model.opened('a', 1, 'text');
  assert.equal(model.fileState('a'), undefined);
  assert.deepEqual(model.regions('a', 1, 4), []);
});

test('every region state has a gutter mark for dark and light themes and a contributed scrollbar colour', () => {
  const fs = require('node:fs');
  const path = require('node:path');
  const vscode = {
    EventEmitter: class { constructor() { this.event = () => ({ dispose() {} }); } fire() {} dispose() {} },
    Uri: { joinPath: (base, ...parts) => path.join(base, ...parts) },
    ThemeColor: class { constructor(id) { this.id = id; } },
    OverviewRulerLane: { Left: 1 },
    window: { createTextEditorDecorationType: options => ({ options, dispose() {} }) }
  };
  const progress = new Progress(vscode, path.join(__dirname, '..'));
  const colours = new Map(require('../package.json').contributes.colors.map(colour => [colour.id, colour.defaults]));
  const states = Object.keys(progress.decorations);
  assert.deepEqual(states, ['checked', 'checking', 'ahead', 'pending', 'paused', 'stopped', 'failed', 'blocked']);
  const icons = new Set();
  for (const state of states) {
    const options = progress.decorations[state].options;
    for (const icon of [options.gutterIconPath, options.light.gutterIconPath]) {
      assert.ok(fs.existsSync(icon), `${state}: ${icon}`);
      icons.add(fs.readFileSync(icon, 'utf8'));
    }
    const defaults = colours.get(options.overviewRulerColor.id);
    assert.ok(defaults, `${state} has a contributed scrollbar colour`);
    assert.deepEqual(Object.keys(defaults).sort(), ['dark', 'highContrast', 'highContrastLight', 'light']);
  }
  // Every mark differs from every other, in each theme.
  assert.equal(icons.size, 2 * states.length);
  // The scrollbar has only colour, so no two states share a hue in any theme.
  for (const theme of ['dark', 'light', 'highContrast', 'highContrastLight']) {
    const hues = states.map(state => colours.get(progress.decorations[state].options.overviewRulerColor.id)[theme].slice(0, 7).toLowerCase());
    assert.equal(new Set(hues).size, states.length, `${theme}: ${hues.join(' ')}`);
  }
});
