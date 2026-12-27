// @ts-check
'use strict';

/**
 * Checking progress where people look, drawn from a {@link CheckingModel}: a
 * mark on every line of a Graded editor's gutter, with both colour and shape
 * distinguishing checked, active, running ahead, waiting, paused, stopped,
 * failed and blocked regions; the
 * same states in the scrollbar; a badge and colour on each theory beneath a
 * theory root, with an outdated verdict greyed, and on each folder above
 * them; and a summary in the status bar. Views only ever redraw from the
 * model, so showing, hiding or switching editors never loses what is known,
 * and a folder is redrawn only when the state it shows changes.
 */
const { CheckingModel, digest } = require('./checking-model');
const { states, verdicts } = require('./media/protocol');

/**
 * The region states. Each has a gutter mark, [media/gutter/<state>.svg], in
 * darker shades for light themes under [media/gutter/light], and a scrollbar
 * mark in the theme colour [graded.overviewRuler.<state>].
 */
const regionStates = Object.freeze([states.checked, states.checking, states.ahead, states.pending, states.paused, states.stopped, states.failed, states.blocked]);

/** Each file state's explorer badge and colour; a file with no state has not been checked. */
const badges = Object.freeze({
  checked: { badge: '✓', tooltip: 'Graded: checked', color: 'testing.iconPassed' },
  checking: { badge: '●', tooltip: 'Graded: checking', color: 'editorWarning.foreground' },
  pending: { badge: '○', tooltip: 'Graded: waiting to check', color: 'editorWarning.foreground' },
  paused: { badge: '‖', tooltip: 'Graded: checking paused', color: 'editorWarning.foreground' },
  failed: { badge: '✗', tooltip: 'Graded: failed', color: 'list.errorForeground' },
  stopped: { badge: '◌', tooltip: 'Graded: not checked, since its server stopped', color: 'disabledForeground' },
  outdated: { badge: '✓?', tooltip: 'Graded: outdated', color: 'disabledForeground' },
  unchecked: { badge: '·', tooltip: 'Graded: not yet checked' }
});

/**
 * An outdated theory keeps its verdict's mark, queried and greyed, and says what changed:
 * opening it, or a theory that imports it, checks it again.
 */
function outdated(theory, name) {
  const verdict = theory?.verdict === states.failed ? states.failed : states.checked;
  const cause = theory?.changed ? `${name(theory.changed)} has changed since` : 'its file has changed since';
  return { badge: verdict === states.failed ? '✗?' : '✓?', color: 'disabledForeground',
    tooltip: `Graded: outdated. It ${verdict}, but ${cause}; open it to check it again.` };
}

/** The same for a folder, from the theories beneath it. */
const folderTooltips = Object.freeze({
  checked: 'Graded: every theory checked', checking: 'Graded: checking', pending: 'Graded: theories waiting to check',
  paused: 'Graded: checking paused', failed: 'Graded: a theory failed',
  outdated: 'Graded: every theory checked, but some are outdated'
});

/** A theory file's name, from its URI. */
function fileName(uri) {
  const name = uri.slice(uri.lastIndexOf('/') + 1);
  try { return decodeURIComponent(name); } catch (_) { return name; }
}

/**
 * What a document waits for, as its server last said: the URI of the
 * document whose check it is [queuedBehind], how far a check of it has
 * discovered its imports, [discovery], or the [imports] it has loaded.
 * @typedef {{ queuedBehind?: string,
 *   discovery?: { read: number, found: number, latest?: string },
 *   imports?: { checked: number, total: number, current: string[], more: number } }} Waiting
 */

/**
 * The tally of a document's imports while they are still loading, for a
 * document in [state] that waits for what [waiting] says: its own check's,
 * or, while it waits behind no other document, the tally of the check an
 * edit of its text superseded, which goes on loading them.
 * @param {string} state
 * @param {Waiting} [waiting]
 */
function loadingImports(state, { queuedBehind, imports } = {}) {
  const loading = state === states.checking || (state === states.pending && !queuedBehind);
  return loading && imports && imports.checked < imports.total ? imports : undefined;
}

/**
 * How far a check has discovered a document's imports, before it knows them
 * all, for a document in [state] that waits for what [waiting] says, as for
 * {@link loadingImports}.
 * @param {string} state
 * @param {Waiting} [waiting]
 */
function discoveringImports(state, { queuedBehind, discovery } = {}) {
  const loading = state === states.checking || (state === states.pending && !queuedBehind);
  return loading && discovery ? discovery : undefined;
}

/**
 * The status-bar summary of a document in [state], given its command states,
 * why it was never checked, and what it waits for: the URI of the document
 * whose check it is [queuedBehind], how far a check of it has found its
 * imports, with the theory read last, or the [imports] it has loaded, with
 * the first theory being checked, by its theory name, and how many others
 * are.
 */
function summary(state, commands, reason, waiting = {}) {
  const total = commands?.length ?? 0;
  const checked = commands?.filter(command => command.state === states.checked).length ?? 0;
  const failed = commands?.find(command => command.state === states.failed);
  const discovery = discoveringImports(state, waiting);
  if (discovery) {
    const latest = discovery.latest ? ` — ${discovery.latest}` : '';
    return `$(sync~spin) Graded: finding imports (${discovery.read} of ${discovery.found} read)${latest}`;
  }
  const imports = loadingImports(state, waiting);
  if (imports) {
    const [first, ...rest] = imports.current ?? [];
    const others = rest.length + (imports.more ?? 0);
    const theories = first ? ` — ${first}${others ? ` +${others}` : ''}` : '';
    return `$(sync~spin) Graded: loading imports (${imports.checked} of ${imports.total})${theories}`;
  }
  switch (state) {
    case states.checking:
      return total ? `$(sync~spin) Graded: ${checked}/${total}` : '$(sync~spin) Graded: checking';
    case states.pending:
      return waiting.queuedBehind ? `$(clock) Graded: waiting for ${fileName(waiting.queuedBehind)}` : '$(clock) Graded: pending';
    case states.paused: return '$(debug-pause) Graded: paused';
    case states.failed:
      if (reason?.kind === 'held') return '$(circle-slash) Graded: not checked';
      if (reason?.kind === 'crashed') return '$(bug) Graded: checking stopped';
      return failed ? `$(error) Graded: failed at line ${failed.range.start.line + 1}` : '$(error) Graded: errors';
    case states.checked: return '$(check) Graded';
    default: return `Graded: ${state}`;
  }
}

/**
 * The status-bar tooltip's account of a document's imports while they load,
 * as for {@link summary}: while they are being found, how many are read of
 * those found so far and the theory read last, and then how many have
 * checked, and every theory being checked that the server names, in full,
 * one to a line.
 */
function importsDetail(state, waiting) {
  const discovery = discoveringImports(state, waiting);
  if (discovery) {
    const lines = [`Finding imports: ${discovery.read} of the ${discovery.found} theories found so far read.`];
    if (discovery.latest) lines.push('Read last:', discovery.latest);
    return lines.join('\n');
  }
  const imports = loadingImports(state, waiting);
  if (!imports) return undefined;
  const lines = [`Loading imports: ${imports.checked} of ${imports.total} checked.`];
  if (imports.current?.length) lines.push('Checking now:', ...imports.current);
  if (imports.more) lines.push(`and ${imports.more} more`);
  return lines.join('\n');
}

/**
 * Whether [relative], a path beneath a theory root, can name a theory: by the
 * server's naming rule, each directory and the file's name before `.grd`
 * starts with an uppercase letter and holds only letters, digits, subscript
 * digits, _ and '. Other files, such as those under `.git` or `_build`, can
 * never be checked.
 */
function theoryPath(relative) {
  return relative.endsWith('.grd') && theoryDirectory(relative.slice(0, -4));
}

/** Whether [relative], a directory beneath a theory root, can hold theories, by the same rule. */
function theoryDirectory(relative) {
  return relative.split('/').every(part => /^[A-Z][A-Za-z0-9_'₀-₉]*$/.test(part));
}

/** The states a folder counts among the theories beneath it. */
const counted = [states.failed, states.checking, states.pending, states.paused, states.checked, states.outdated];

/**
 * The state a folder shows from the counts of its theories' states: failed if
 * any failed, else checking, waiting or paused if any is, else checked if all
 * are, or outdated if all are checked or outdated.
 */
function aggregate(counts) {
  for (const state of [states.failed, states.checking, states.pending, states.paused]) if (counts[state]) return state;
  if (counts.total && counts.checked === counts.total) return states.checked;
  if (counts.total && counts.checked + counts.outdated === counts.total) return states.outdated;
  return undefined;
}

/**
 * [regions] with each run of adjacent regions in the same state, for the same
 * reason, drawn as one: a large checked file is then a handful of ranges
 * rather than one for every command.
 */
function merged(regions) {
  const result = [];
  for (const region of regions) {
    const last = result.at(-1);
    if (last && last.state === region.state && last.reason === region.reason && last.end + 1 >= region.start) {
      last.end = Math.max(last.end, region.end);
    } else result.push({ ...region });
  }
  return result;
}

class Progress {
  /**
   * [layout()] gives each workspace folder's URI and its theory root's URI:
   * the explorer marks theories beneath a root, and folders up to their
   * workspace folder.
   */
  constructor(vscode, extensionUri, layout = () => []) {
    this.vscode = vscode;
    this.layout = layout;
    this.model = new CheckingModel();
    /** Every theory file beneath a theory root, by URI, so that unchecked ones and folders can be decorated. */
    this.files = new Set();
    /** The state each theory file was last counted in, by URI. */
    this.counted = new Map();
    /** Each folder's counts of the states of the theories beneath it. */
    this.counts = new Map();
    /** How each theory file was last shown in the explorer, so that an unchanged badge is not redrawn. */
    this.shown = new Map();
    /** Called when a folder comes to hold theories, or no longer does. */
    this.foldersChanged = () => {};
    this.changed = new vscode.EventEmitter();
    this.onDidChangeFileDecorations = this.changed.event;
    this.decorations = Object.fromEntries(regionStates.map(state => [state,
      vscode.window.createTextEditorDecorationType({
        gutterIconPath: vscode.Uri.joinPath(extensionUri, 'media', 'gutter', `${state}.svg`), gutterIconSize: 'contain',
        light: { gutterIconPath: vscode.Uri.joinPath(extensionUri, 'media', 'gutter', 'light', `${state}.svg`) },
        overviewRulerColor: new vscode.ThemeColor(`graded.overviewRuler.${state}`), overviewRulerLane: vscode.OverviewRulerLane.Left
      })]));
    this.subscription = this.model.onDidChange(uris => this.update(uris));
  }

  /** Whether [uri] is beneath a theory root, at a path that [named] accepts. */
  beneathRoot(uri, named) {
    return this.layout().some(({ root }) => {
      const prefix = root.replace(/\/$/, '') + '/';
      if (!uri.startsWith(prefix)) return false;
      try { return named(decodeURIComponent(uri.slice(prefix.length))); } catch (_) { return false; }
    });
  }

  /**
   * The theories beneath the folder [uri], from the theory files found
   * beneath the theory roots, each as {uri, name}, by name: Demo/Example.grd
   * beneath its root is the theory Demo.Example.
   */
  theoriesIn(uri) {
    const folder = uri.replace(/\/$/, '') + '/';
    const theories = [];
    for (const file of this.files) {
      if (!file.startsWith(folder)) continue;
      for (const { root } of this.layout()) {
        const prefix = root.replace(/\/$/, '') + '/';
        if (!file.startsWith(prefix)) continue;
        try { theories.push({ uri: file, name: decodeURIComponent(file.slice(prefix.length, -'.grd'.length)).split('/').join('.') }); }
        catch (_) { /* A file whose path cannot be read names no theory. */ }
        break;
      }
    }
    return theories.sort((a, b) => a.name < b.name ? -1 : a.name > b.name ? 1 : 0);
  }

  /** The URIs of the folders at or beneath a theory root that hold theories. */
  theoryFolders() {
    const roots = this.layout().map(({ root }) => root.replace(/\/$/, ''));
    return [...this.counts.keys()].filter(folder => roots.some(root => folder === root || folder.startsWith(root + '/')));
  }

  /** Whether [uri] is a theory file beneath a theory root, which the explorer marks. */
  checkable(uri) { return this.beneathRoot(uri, theoryPath); }

  /**
   * Whether [uri], if a directory, is one beneath a theory root that can hold
   * theories. A directory moved there is reported once, as created, and must
   * be searched for the theories in it.
   */
  holdsTheories(uri) { return this.beneathRoot(uri, theoryDirectory); }

  /**
   * A file or directory was deleted, perhaps by a move: forget the theories
   * beneath it. A directory is reported once, not for each theory in it.
   */
  removed(uri) {
    if (!this.counts.has(uri)) return;
    const gone = [...this.files].filter(file => file.startsWith(uri + '/'));
    for (const file of gone) this.model.fileChanged(file);
    this.track(gone, false);
  }

  /** The folders from [uri]'s parent up to its workspace folder, as URI strings. */
  ancestors(uri) {
    const roots = this.layout().map(({ folder }) => folder.replace(/\/$/, ''));
    const root = roots.find(candidate => uri.startsWith(candidate + '/'));
    if (!root) return [];
    const result = [];
    for (let at = uri.lastIndexOf('/'); at > root.length; at = uri.lastIndexOf('/', at - 1)) result.push(uri.slice(0, at));
    result.push(root);
    return result;
  }

  /**
   * Count [file] in [state] instead of the state it was counted in, adding
   * to [folders] each folder whose shown state changes as a result.
   */
  recount(file, state, folders) {
    const before = this.counted.get(file);
    const present = this.files.has(file);
    if (this.counted.has(file) ? present && before === state : !present) return;
    for (const folder of this.ancestors(file)) {
      let counts = this.counts.get(folder);
      if (!counts) {
        counts = { total: 0, ...Object.fromEntries(counted.map(each => [each, 0])) };
        this.counts.set(folder, counts);
        this.foldersChanged();
      }
      const shown = aggregate(counts);
      if (this.counted.has(file)) { counts.total -= 1; if (counted.includes(before)) counts[before] -= 1; }
      if (present) { counts.total += 1; if (counted.includes(state)) counts[state] += 1; }
      if (!counts.total) { this.counts.delete(folder); this.foldersChanged(); }
      if (aggregate(counts) !== shown) folders.add(folder);
    }
    if (present) this.counted.set(file, state); else this.counted.delete(file);
  }

  /**
   * Redraw what shows [uris]: their editors, their explorer entries, and the
   * folders above them whose shown state changed.
   */
  update(uris) {
    const fired = new Set();
    for (const uri of uris) {
      this.render(uri);
      if (!this.files.has(uri)) continue;
      const look = appearanceKey(this.appearance(uri));
      if (this.shown.get(uri) !== look) { this.shown.set(uri, look); fired.add(uri); }
      this.recount(uri, this.model.shownState(uri), fired);
    }
    if (fired.size) this.changed.fire([...fired].map(uri => this.vscode.Uri.parse(uri)));
  }

  /**
   * Theory files found or created ([true]) or deleted ([false]); only those
   * beneath a theory root are kept. However many there are, the explorer
   * asks again only for the entries it shows.
   */
  track(uris, present = true) {
    const folders = new Set();
    let changed = false;
    for (const uri of uris) {
      if (present ? this.files.has(uri) || !this.checkable(uri) : !this.files.has(uri)) continue;
      if (present) this.files.add(uri); else { this.files.delete(uri); this.shown.delete(uri); }
      changed = true;
      this.recount(uri, this.model.shownState(uri), folders);
    }
    if (changed) this.changed.fire(undefined);
  }

  /**
   * The theory roots moved: keep only the files beneath the new ones that
   * the model knows, and let the caller find the rest again.
   */
  retrack() {
    this.files.clear(); this.counted.clear(); this.counts.clear(); this.shown.clear();
    this.foldersChanged();
    this.changed.fire(undefined);
    this.track(this.model.known());
  }

  /**
   * A [graded/status] notification for a document's current version. A
   * verdict records which text it describes, so that it applies again if the
   * same text is opened once more.
   */
  status(message) {
    this.model.status(message);
    if (!verdicts.includes(message.state)) return;
    const document = (this.vscode.workspace?.textDocuments || []).find(open => open.uri.toString() === message.uri);
    if (document?.version === message.version) this.model.settled(message.uri, message.version, digestOf(document));
  }

  /** A [graded/progress] notification for a document's current version. */
  progress(message) { this.model.progress(message); }

  /** A [graded/theories] notification. */
  theories(message) {
    if (!Array.isArray(message?.theories)) return;
    this.track(message.theories.filter(theory => theory.state !== states.unchecked).map(theory => theory.uri));
    this.model.report(message.theories);
  }

  opened(document) {
    if (document.languageId !== 'graded') return;
    this.track([document.uri.toString()]);
    this.model.opened(document.uri.toString(), document.version, digestOf(document));
  }

  /** An edit makes everything from its first change onwards pending until the server reports again. */
  edited(event) {
    const uri = event.document.uri.toString();
    this.model.edited(uri, event.document.version, event.contentChanges || []);
  }

  closed(uri) { this.model.closed(uri); }

  /** A server has gone: its verdicts stand, unconfirmed, and what it was checking has stopped. */
  forgetWhere(predicate) { this.model.serverGone(predicate); }

  /** A file as people know it: its path in the workspace. */
  name(uri) {
    const target = this.vscode.Uri.parse(uri);
    return this.vscode.workspace.asRelativePath(target, false);
  }

  /** The status-bar text for a document, from the state its server last reported. */
  summary(document, state) {
    const uri = document.uri.toString();
    return summary(state, this.model.commands(uri, document.version), this.model.reason(uri, document.version),
      this.model.waiting(uri, document.version));
  }

  /** The status-bar tooltip's account of [document]'s imports while they load, if they are loading. */
  importsDetail(document, state) {
    const uri = document.uri.toString();
    return importsDetail(state, this.model.waiting(uri, document.version));
  }

  /** Why the server never checked [document] as it is, if it says. */
  reason(document) { return this.model.reason(document.uri.toString(), document.version); }

  /** Decorate every visible editor showing [uri], or every visible Graded editor. */
  render(uri) {
    for (const editor of this.vscode.window.visibleTextEditors || []) {
      if (editor.document.languageId !== 'graded' || (uri && editor.document.uri.toString() !== uri)) continue;
      const ranges = Object.fromEntries(regionStates.map(state => [state, []]));
      for (const region of merged(this.model.regions(editor.document.uri.toString(), editor.document.version, editor.document.lineCount))) {
        const range = new this.vscode.Range(region.start, 0, region.end, Number.MAX_SAFE_INTEGER);
        ranges[region.state]?.push(region.reason ? { range, hoverMessage: region.reason } : { range });
      }
      for (const [state, type] of Object.entries(this.decorations)) editor.setDecorations(type, ranges[state]);
    }
  }

  /** How the explorer shows the theory file [key]: its badge, tooltip and theme colour, if any. */
  appearance(key) {
    const state = this.model.shownState(key);
    const badge = state === states.outdated ? outdated(this.model.theory(key), file => this.name(file)) : badges[state || states.unchecked];
    const tooltip = (state === this.model.fileState(key) ? badge.tooltip : `${badge.tooltip}; checking it again`)
      + (state && !this.model.confirmed(key) ? ' (from an earlier session or server; not yet confirmed)' : '');
    return { badge: badge.badge, tooltip, color: badge.color };
  }

  provideFileDecoration(uri) {
    const key = uri.toString();
    if (this.files.has(key)) {
      const look = this.appearance(key);
      this.shown.set(key, appearanceKey(look));
      return { badge: look.badge, tooltip: look.tooltip, ...(look.color ? { color: new this.vscode.ThemeColor(look.color) } : {}) };
    }
    const counts = this.counts.get(key.replace(/\/$/, ''));
    const folder = counts && aggregate(counts);
    if (!folder) return undefined;
    const badge = badges[folder];
    return { badge: badge.badge, tooltip: folderTooltips[folder], color: new this.vscode.ThemeColor(badge.color) };
  }

  dispose() {
    this.subscription.dispose();
    for (const type of Object.values(this.decorations)) type.dispose();
    this.changed.dispose();
  }
}

/** A file's explorer appearance as one comparable value. */
const appearanceKey = ({ badge, tooltip, color }) => `${badge}\u0000${tooltip}\u0000${color || ''}`;

const digestOf = document => typeof document.getText === 'function' ? digest(document.getText()) : undefined;

module.exports = { Progress, importsDetail, summary };
