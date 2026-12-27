'use strict';
// Write test/vscode-keybindings.json, the keys VS Code binds by default on each
// platform, which keybindings.test.js keeps the extension's keys clear of.
// Run it with the workbench bundle of a VS Code installation, by default the
// one in /Applications:
//
//   node scripts/vscode-keybindings.js [.../out/vs/workbench/workbench.desktop.main.js]
//
// The bundle registers each default key as a number: a key code in the low
// byte and a modifier in each of four higher bits, or two such numbers joined
// into a chord. Its table of key codes names them. A key given for one
// platform (mac:, win: or linux:) replaces the shared one there. The when
// clauses are not read: a key VS Code binds in any context is listed.
const fs = require('node:fs');
const path = require('node:path');

const bundle = process.argv[2]
  || '/Applications/Visual Studio Code.app/Contents/Resources/app/out/vs/workbench/workbench.desktop.main.js';
const product = JSON.parse(fs.readFileSync(path.resolve(path.dirname(bundle), '../../../package.json'), 'utf8'));
const source = fs.readFileSync(bundle, 'utf8');

// [immutable, scan code, its name, key code, the key's name, ...]
const names = new Map();
for (const [, code, name] of source.slice(0, 200000).matchAll(/\[[01],\d+,"[A-Za-z0-9]*",(\d+),"((?:\\.|[^"\\])*)"/g)) {
  const key = JSON.parse(`"${name}"`);
  if (key && !names.has(Number(code))) names.set(Number(code), key.toLowerCase());
}

/** A key number as modifiers and key, cmd meaning Cmd on a Mac and Ctrl elsewhere. */
function key(number) {
  const name = names.get(number & 255);
  if (name === undefined) return undefined;
  const modifiers = [[2048, 'cmd'], [256, 'winctrl'], [1024, 'shift'], [512, 'alt']]
    .filter(([bit]) => number & bit).map(([, modifier]) => modifier);
  return [...modifiers, name].join('+');
}

const expression = String.raw`([A-Za-z_$][\w$]*\(\d+,\d+\)|\d+(?:\|\d+)*)`;
/** A key or chord as the bundle writes it. */
function chord(text) {
  const joined = /^[A-Za-z_$][\w$]*\((\d+),(\d+)\)$/.exec(text);
  if (joined) {
    const [first, second] = [key(Number(joined[1])), key(Number(joined[2]))];
    return first && second ? `${first} ${second}` : undefined;
  }
  return key(text.split('|').reduce((value, part) => value | Number(part), 0));
}

/** The bounds of the object literal around an index. */
function enclosing(index) {
  let depth = 0, start = index, stop = index;
  while (start > 0) {
    const c = source[--start];
    if (c === '}') depth += 1;
    else if (c === '{') { if (depth === 0) break; depth -= 1; }
  }
  depth = 0;
  for (; stop < source.length; stop += 1) {
    const c = source[stop];
    if (c === '{') depth += 1;
    else if (c === '}') { if (depth === 0) break; depth -= 1; }
  }
  return [start, stop];
}

/** An object's text with everything nested inside it blanked. */
function outermost(text) {
  let depth = 0, result = '';
  for (const c of text) {
    if ('{[('.includes(c)) depth += 1;
    result += depth === 0 || ('{[('.includes(c) && depth === 1) ? c : ' ';
    if ('}])'.includes(c)) depth -= 1;
  }
  return result;
}

const platforms = ['mac', 'win', 'linux'];
const found = { mac: new Set(), win: new Set(), linux: new Set() };
// A key may depend on the environment, as `primary:isWeb?void 0:3118`
// does; both alternatives are listed.
const alternative = String.raw`(?:${expression}|void 0)`;
const primary = new RegExp(String.raw`(?<![\w$])primary:(?:[\w$!.]+\?${alternative}:)?${alternative}`, 'g');
for (const match of source.matchAll(primary)) {
  const [start, stop] = enclosing(match.index);
  const body = source.slice(start + 1, stop), shape = outermost(body);
  const chords = [match[1], match[2]].filter(Boolean).map(chord);
  const secondary = /secondary:\[/.exec(shape);
  if (secondary) {
    const inner = body.slice(secondary.index + secondary[0].length, body.indexOf(']', secondary.index));
    for (const [text] of inner.matchAll(new RegExp(expression, 'g'))) chords.push(chord(text));
  }
  const own = platforms.find(platform => source.slice(start - platform.length - 1, start) === `${platform}:`);
  const targets = own ? [own] : platforms.filter(platform => !new RegExp(String.raw`(?<![\w$])${platform}:\{`).test(shape));
  for (const platform of targets) for (const each of chords) if (each) found[platform].add(each);
}

/** A chord with each key's modifiers in VS Code's order. */
function ordered(text) {
  const order = ['ctrl', 'shift', 'alt', 'cmd', 'meta'];
  return text.toLowerCase().split(' ').map(part => {
    const names = part.split('+'), pressed = names.pop();
    return [...names.sort((a, b) => order.indexOf(a) - order.indexOf(b)), pressed].join('+');
  }).join(' ');
}

/** A chord of the bundle in the names keybindings use on a platform. */
function concrete(text, platform) {
  const mac = platform === 'mac';
  return ordered(text.split(' ').map(part => part.split('+')
    .map(name => ({ cmd: mac ? 'cmd' : 'ctrl', winctrl: mac ? 'ctrl' : 'meta' })[name] || name).join('+')).join(' '));
}

const result = { vscode: product.version };
for (const platform of platforms) result[platform] = new Set([...found[platform]].map(text => concrete(text, platform)));

// The extensions built into VS Code declare their keys as extensions do, as
// written for each platform, where win and meta both name the Windows key and
// cmd names it on Windows and Linux.
const extensions = path.resolve(path.dirname(bundle), '../../../extensions');
for (const name of fs.readdirSync(extensions)) {
  const manifest = path.join(extensions, name, 'package.json');
  if (!fs.existsSync(manifest)) continue;
  for (const binding of JSON.parse(fs.readFileSync(manifest, 'utf8')).contributes?.keybindings || [])
    for (const platform of platforms) {
      const written = binding[platform] || binding.key;
      const windowsKey = platform === 'mac' ? 'cmd' : 'meta';
      if (written) result[platform].add(ordered(written.toLowerCase().split(' ').map(part => part.split('+')
        .map(name => ['win', 'meta', 'cmd'].includes(name) ? windowsKey : name).join('+')).join(' ')));
    }
}

for (const platform of platforms) result[platform] = [...result[platform]].sort();
fs.writeFileSync(path.join(__dirname, '..', 'test', 'vscode-keybindings.json'), `${JSON.stringify(result, null, 1)}\n`);
