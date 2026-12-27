'use strict';
// The extension's keys leave VS Code's own defaults alone: each is free on
// every platform, or shared only with a default that applies where the
// extension's key cannot, as named below.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { keybindings } = require('../package.json').contributes;
const defaults = require('./vscode-keybindings.json');

const platforms = ['mac', 'win', 'linux'];
const order = ['ctrl', 'shift', 'alt', 'cmd', 'meta'];
/** A chord as vscode-keybindings.json writes it. */
const ordered = text => text.toLowerCase().split(' ').map(part => {
  const names = part.split('+'), pressed = names.pop();
  return [...names.sort((a, b) => order.indexOf(a) - order.indexOf(b)), pressed].join('+');
}).join(' ');

// Keys shared with a default of VS Code, and where that default applies:
// never in a theory's text or the Goals view.
const shared = new Map([
  ['linux ctrl+alt+g', 'the terminal, where it sends Ctrl+G'],
  ['mac alt+cmd+l', 'the find input, where it toggles Find in Selection, and the search editor'],
  ['mac alt+cmd+p', 'the replace input, where it toggles Preserve Case, and the Keyboard Shortcuts editor'],
]);

test('the defaults read from VS Code hold the keys of Auto Fix', () => {
  assert.ok(defaults.mac.includes('alt+cmd+.'));
  assert.ok(defaults.win.includes('shift+alt+.'));
  assert.ok(defaults.linux.includes('shift+alt+.'));
});

test('every key is free of VS Code\'s defaults, or shared only where the default cannot apply', () => {
  const taken = Object.fromEntries(platforms.map(platform => [platform, new Set(defaults[platform])]));
  const used = new Set();
  for (const binding of keybindings)
    for (const platform of platforms) {
      const written = binding[platform] || binding.key;
      if (!written) continue;
      const chord = `${platform} ${ordered(written)}`;
      if (!taken[platform].has(ordered(written))) continue;
      used.add(chord);
      assert.ok(shared.has(chord), `${binding.command} takes ${chord}, which VS Code binds by default`);
      // The default applies outside a theory's text and the Goals view, so
      // the extension's key applies only there.
      for (const alternative of binding.when.split('||'))
        assert.match(alternative, /\beditorTextFocus\b|focusedView == graded\.goals/,
          `${binding.command} on ${chord} must need the editor's text or the Goals view in "${alternative.trim()}"`);
    }
  assert.deepEqual([...shared.keys()].filter(chord => !used.has(chord)), [], 'every shared key is still used');
});
