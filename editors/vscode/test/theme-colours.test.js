'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { parseJsonc, readTheme, resolve, activeThemeName, load } = require('../theme-colours');

test('the active theme follows the system\'s colour scheme and high-contrast mode as VS Code does', () => {
  const kinds = { Light: 1, Dark: 2, Contrast: 3, 'Chosen Contrast': 3 };
  const named = (values, kind) => activeThemeName(setting => values[setting], kind, name => kinds[name] === kind);
  const preferences = { 'workbench.colorTheme': 'Light', 'workbench.preferredDarkColorTheme': 'Dark',
    'workbench.preferredLightColorTheme': 'Light', 'workbench.preferredHighContrastColorTheme': 'Contrast' };
  assert.equal(named(preferences, 1), 'Light');
  // Without following the system, the chosen theme is shown whatever its kind.
  assert.equal(named(preferences, 2), 'Light');
  assert.equal(named({ ...preferences, 'window.autoDetectColorScheme': true }, 2), 'Dark');
  // High-contrast mode is followed by default, unless a high-contrast theme was chosen.
  assert.equal(named(preferences, 3), 'Contrast');
  assert.equal(named({ ...preferences, 'window.autoDetectHighContrast': false }, 3), 'Light');
  assert.equal(named({ ...preferences, 'workbench.colorTheme': 'Chosen Contrast' }, 3), 'Chosen Contrast');
});

test('the colours come from the theme that is active, not merely the one chosen', () => {
  const fs = require('node:fs');
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-themes-'));
  const values = { colorTheme: 'Chosen Light', preferredDarkColorTheme: 'Preferred Dark', autoDetectColorScheme: true };
  const files = { 'light.json': '#111111', 'dark.json': '#222222' };
  try {
    for (const [file, colour] of Object.entries(files)) {
      fs.writeFileSync(path.join(directory, file), JSON.stringify({ tokenColors: [{ scope: 'variable', settings: { foreground: colour } }] }));
    }
    const vscode = {
      window: { activeColorTheme: { kind: 2 } },
      workspace: { getConfiguration: () => ({ get: key => values[key] }) },
      extensions: { all: [{ extensionPath: directory, packageJSON: { contributes: { themes: [
        { label: 'Chosen Light', uiTheme: 'vs', path: 'light.json' }, { label: 'Preferred Dark', uiTheme: 'vs-dark', path: 'dark.json' }] } } }] }
    };
    assert.equal(load(vscode).variable, '#222222');
    values.autoDetectColorScheme = false;
    assert.equal(load(vscode).variable, '#111111');
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
});

test('the editor\'s text colour comes from the theme, its includes, and the user\'s customisations', () => {
  const files = {
    [path.resolve('/themes/base.json')]: '{ "colors": { "editor.foreground": "#101010", "editor.background": "#f0f0f0" } }',
    [path.resolve('/themes/custom.json')]: '{ "include": "./base.json", "colors": { "editor.foreground": "#abcdef" } }'
  };
  assert.equal(resolve(readTheme(path.resolve('/themes/base.json'), name => files[name]), 'Base').foreground, '#101010');
  const theme = readTheme(path.resolve('/themes/custom.json'), name => files[name]);
  assert.equal(theme.colors['editor.background'], '#f0f0f0');
  assert.equal(resolve(theme, 'Custom').foreground, '#abcdef');
  assert.equal(resolve(theme, 'Custom', {}, {}, { 'editor.foreground': '#000001' }).foreground, '#000001');
  assert.equal(resolve(theme, 'Custom', {}, {}, { 'editor.foreground': '#000001', '[Custom]': { 'editor.foreground': '#000002' } }).foreground, '#000002');
  assert.equal(resolve({ tokenColors: [], semanticTokenColors: {} }, 'Bare').foreground, undefined);
});

test('hover mathematics is drawn in the theme\'s text colour, or the default for its kind', async () => {
  const { createDocumentation } = require('../documentation');
  const vscode = {
    window: { activeColorTheme: { kind: 2 } },
    workspace: { getConfiguration: () => ({ get: (_key, fallback) => fallback }) },
    MarkdownString: class { constructor(value) { this.value = value; } }
  };
  const drawn = async foreground => {
    const documentation = createDocumentation(vscode, () => {}, () => foreground);
    try {
      const markdown = await documentation.markdown({ value: '![formula](graded-math:inline,x)' }, { uri: { toString: () => 'file:///A.grd' } }, { line: 0, character: 0 });
      const uri = markdown.value.match(/\((data:image\/svg\+xml;base64,[^)]*)\)/)[1];
      return Buffer.from(uri.slice(uri.indexOf(',') + 1), 'base64').toString('utf8');
    } finally { documentation.dispose(); }
  };
  assert.ok((await drawn('#abcdef')).includes('#abcdef'));
  assert.ok((await drawn(undefined)).includes('#cccccc'));
});

test('theme files may contain comments and trailing commas, but strings keep their slashes', () => {
  assert.deepEqual(parseJsonc('{ // a comment\n "a": "http://x", /* block */ "b": [1, 2,], }'), { a: 'http://x', b: [1, 2] });
});

test('an included theme supplies rules the including theme overrides', () => {
  const files = {
    [path.resolve('/themes/base.json')]: '{ "tokenColors": [ { "scope": "entity.name.function", "settings": { "foreground": "#111111" } },'
      + ' { "scope": "variable", "settings": { "foreground": "#222222" } } ] }',
    [path.resolve('/themes/dark.json')]: '{ "include": "./base.json", // the base\n "tokenColors": ['
      + ' { "scope": ["entity.name.function"], "settings": { "foreground": "#333333" } },'
      + ' { "scope": "keyword.operator, meta.x keyword", "settings": { "foreground": "#444444" } } ] }'
  };
  const theme = readTheme(path.resolve('/themes/dark.json'), name => files[name]);
  const colours = resolve(theme, 'Dark');
  assert.equal(colours.function, '#333333');
  assert.equal(colours.variable, '#222222');
  // A descendant selector needs a scope stack, so it never colours a single token.
  assert.equal(colours.operator, '#444444');
  assert.equal(colours.type, undefined);
});

test('the most specific scope wins, then semantic colours, then the user\'s customisations', () => {
  const theme = { semanticHighlighting: true, semanticTokenColors: { type: '#555555' }, tokenColors: [
    { scope: 'entity.name', settings: { foreground: '#666666' } },
    { scope: 'entity.name.function.graded', settings: { foreground: '#777777' } }] };
  assert.equal(resolve(theme, 'T').function, '#777777');
  assert.equal(resolve(theme, 'T').type, '#555555');
  assert.equal(resolve({ ...theme, semanticHighlighting: false }, 'T').type, '#666666');
  const customised = resolve(theme, 'T', { '[T]': { textMateRules: [{ scope: 'entity.name.function.graded', settings: { foreground: '#888888' } }] } },
    { rules: { variable: { foreground: '#999999' } } });
  assert.equal(customised.function, '#888888');
  assert.equal(customised.variable, '#999999');
});

test('a theme that cannot be found is said not to be, once, and terms keep the default colours', () => {
  const { load } = require('../theme-colours');
  const traced = [];
  const vscode = {
    extensions: { all: [] },
    window: { activeColorTheme: { kind: 2 } },
    workspace: { getConfiguration: () => ({ get: key => key === 'colorTheme' ? 'Remote Only Dark' : undefined }) }
  };
  assert.deepEqual(load(vscode, line => traced.push(line)), {});
  assert.equal(traced.length, 1);
  assert.match(traced[0], /"Remote Only Dark" is not installed where this extension runs/);
});
