'use strict';

/**
 * The colours the active theme gives each semantic token type the server
 * sends, so that terms in the Graded views are coloured as the same names are
 * in the editor. A webview cannot read the editor's token colours, so they
 * are resolved here from the theme's own files: its semantic token colours
 * where it enables them, and otherwise its TextMate rules for the scopes the
 * extension maps each token type to, as the editor itself falls back.
 */
const fs = require('node:fs');
const path = require('node:path');

/** The token types terms carry, each with the scopes the editor colours it by, most specific first. */
const scopes = Object.freeze({
  variable: ['variable.other.readwrite.graded', 'variable.other.readwrite', 'variable'],
  function: ['entity.name.function.graded', 'entity.name.function', 'support.function'],
  enumMember: ['entity.name.type.constructor.graded', 'variable.other.enummember', 'entity.name.type'],
  type: ['entity.name.type.graded', 'entity.name.type', 'support.type'],
  operator: ['keyword.operator.graded', 'keyword.operator']
});

/** Theme files are JSON with comments and trailing commas. */
function parseJsonc(text) {
  let result = '';
  for (let i = 0; i < text.length; i++) {
    const character = text[i];
    if (character === '"') {
      const start = i;
      for (i++; i < text.length && text[i] !== '"'; i++) if (text[i] === '\\') i++;
      result += text.slice(start, i + 1);
    } else if (character === '/' && text[i + 1] === '/') {
      while (i < text.length && text[i] !== '\n') i++;
      result += '\n';
    } else if (character === '/' && text[i + 1] === '*') {
      i += 2;
      while (i < text.length && !(text[i] === '*' && text[i + 1] === '/')) i++;
      i++;
    } else result += character;
  }
  return JSON.parse(result.replace(/,(\s*[}\]])/g, '$1'));
}

/** A theme file and those it includes, the including file's rules last so that they win. */
function readTheme(file, read = name => fs.readFileSync(name, 'utf8'), depth = 0) {
  const theme = parseJsonc(read(file));
  const included = theme.include && depth < 8 ? readTheme(path.resolve(path.dirname(file), theme.include), read, depth + 1)
    : { tokenColors: [], semanticTokenColors: {}, colors: {} };
  const tokenColors = typeof theme.tokenColors === 'string'
    ? readTheme(path.resolve(path.dirname(file), theme.tokenColors), read, depth + 1).tokenColors : theme.tokenColors || [];
  return {
    semanticHighlighting: theme.semanticHighlighting ?? included.semanticHighlighting,
    tokenColors: [...included.tokenColors, ...tokenColors],
    semanticTokenColors: { ...included.semanticTokenColors, ...(theme.semanticTokenColors || {}) },
    colors: { ...included.colors, ...(theme.colors || {}) }
  };
}

/** A rule's selectors; descendant selectors, which need a scope stack, never match a single scope. */
function selectors(rule) {
  const scope = Array.isArray(rule.scope) ? rule.scope : String(rule.scope ?? '').split(',');
  return scope.map(selector => selector.trim()).filter(selector => selector && !/\s/.test(selector));
}

/** The foreground of the most specific rule matching [scope], the later of equals. */
function textMateColour(rules, scope) {
  let best;
  let length = -1;
  for (const rule of rules) {
    const foreground = rule.settings?.foreground;
    if (!foreground) continue;
    for (const selector of selectors(rule)) {
      if ((scope === selector || scope.startsWith(selector + '.')) && selector.length >= length) {
        best = foreground; length = selector.length;
      }
    }
  }
  return best;
}

function semanticColour(rules, token) {
  const value = rules?.[token];
  return typeof value === 'string' ? value : value?.foreground;
}

/**
 * The colour of each token type under [theme] (as {@link readTheme} gives it)
 * and the user's customisations for [name], or undefined where neither
 * decides one, and as [foreground] the editor's text colour.
 */
function resolve(theme, name, tokenCustomisations = {}, semanticCustomisations = {}, colourCustomisations = {}) {
  const scoped = customisations => ({ ...customisations, ...(customisations?.[`[${name}]`] || {}) });
  const tokens = scoped(tokenCustomisations);
  const semantic = scoped(semanticCustomisations);
  const rules = [...theme.tokenColors, ...(tokens.textMateRules || [])];
  const semanticEnabled = semantic.enabled ?? theme.semanticHighlighting ?? false;
  const shortcuts = { variable: tokens.variables, function: tokens.functions, type: tokens.types };
  const colours = {};
  for (const [token, candidates] of Object.entries(scopes)) {
    const shortcut = shortcuts[token];
    colours[token] = semanticColour(semantic.rules, token)
      ?? (semanticEnabled ? semanticColour(theme.semanticTokenColors, token) : undefined)
      ?? candidates.map(scope => textMateColour(rules, scope)).find(Boolean)
      ?? (typeof shortcut === 'string' ? shortcut : shortcut?.foreground);
  }
  colours.foreground = scoped(colourCustomisations)['editor.foreground'] ?? theme.colors?.['editor.foreground'];
  return colours;
}

/** The settings that choose the active theme or change its colours. */
const settings = Object.freeze(['workbench.colorTheme', 'workbench.preferredDarkColorTheme', 'workbench.preferredLightColorTheme',
  'workbench.preferredHighContrastColorTheme', 'workbench.preferredHighContrastLightColorTheme', 'window.autoDetectColorScheme',
  'window.autoDetectHighContrast', 'editor.tokenColorCustomizations', 'editor.semanticTokenColorCustomizations',
  'workbench.colorCustomizations']);

/** The base theme each kind of active colour theme (light, dark, high contrast, high contrast light) is built on. */
const baseThemes = Object.freeze({ 1: 'vs', 2: 'vs-dark', 3: 'hc-black', 4: 'hc-light' });

/**
 * The name of the active theme, of [kind], with [get] reading a setting.
 * Following the system's colour scheme, VS Code shows the preferred theme
 * for that scheme instead of workbench.colorTheme, and following the
 * system's high-contrast mode, the preferred high-contrast theme. A chosen
 * high-contrast theme, which [isKind] recognises as of the active kind,
 * is shown as chosen.
 */
function activeThemeName(get, kind, isKind) {
  const highContrast = kind === 3 || kind === 4;
  const following = get('window.autoDetectColorScheme') === true || (highContrast && get('window.autoDetectHighContrast') !== false);
  const preferred = {
    1: 'workbench.preferredLightColorTheme', 2: 'workbench.preferredDarkColorTheme',
    3: 'workbench.preferredHighContrastColorTheme', 4: 'workbench.preferredHighContrastLightColorTheme'
  }[kind];
  const chosen = get('workbench.colorTheme');
  const candidate = following && preferred ? get(preferred) : undefined;
  return candidate && !(highContrast && isKind(chosen)) ? candidate : chosen;
}

/** The active theme's colours, or nothing when its files cannot be found or read. */
function load(vscode, trace = () => {}) {
  const editor = vscode.workspace.getConfiguration('editor');
  const contributions = vscode.extensions.all.flatMap(extension => (extension.packageJSON?.contributes?.themes || [])
    .map(contributed => ({ extension, contributed })));
  const find = name => contributions.find(({ contributed }) => contributed.id === name || contributed.label === name);
  const kind = vscode.window.activeColorTheme?.kind;
  const name = activeThemeName(setting => {
    const [section, key] = setting.split('.');
    return vscode.workspace.getConfiguration(section).get(key);
  }, kind, name => find(name)?.contributed.uiTheme === baseThemes[kind]);
  const found = find(name);
  if (!found) {
    // A remote window runs this extension beside the workspace, where a theme installed only on the local side is not.
    if (name) trace(`Theme colours: the theme "${name}" is not installed where this extension runs, so terms keep the default colours.`);
    return {};
  }
  try {
    const theme = readTheme(path.join(found.extension.extensionPath, found.contributed.path));
    return resolve(theme, name, editor.get('tokenColorCustomizations') || {},
      editor.get('semanticTokenColorCustomizations') || {},
      vscode.workspace.getConfiguration('workbench').get('colorCustomizations') || {});
  } catch (error) {
    trace(`Theme colours: ${found.contributed.path}: ${error.message}`);
    return {};
  }
}

module.exports = { settings, parseJsonc, readTheme, resolve, activeThemeName, load };
