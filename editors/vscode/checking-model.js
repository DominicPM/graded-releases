// @ts-check
'use strict';

/**
 * What is known about checking, by URI, apart from any view of it: each open
 * document's state and command states for a version of its text, and every
 * theory's state as its server last reported it. Nothing here is cleared by
 * a view being shown or hidden, by a progress report, or by a new version
 * being checked: a known state is replaced only by a newer one, and an edit
 * turns the commands it touches, and those after them, pending. A theory's
 * state is its server's: the server reports a closed theory [outdated] once
 * an import's outcome or its own file changes, keeping its last verdict, and
 * nothing here waits for a server to revisit a theory. A server that stops
 * leaves its last states standing, unconfirmed, until another reports; a
 * theory's state lasts across a window reload for as long as its file, and
 * the files it imports, are unchanged, and is outdated after.
 */
const { states, verdicts: verdictStates } = require('./media/protocol');
const { isCount: count } = require('./server-protocol');

/**
 * The states that are no verdict, of documents, theories and commands: being
 * checked, a lemma whose proof runs [ahead] of the ordered check, waiting,
 * paused, or left [stopped] by a server that went away before reaching a
 * verdict.
 */
const unsettled = new Set([states.checking, states.ahead, states.pending, states.paused, states.stopped]);

/** A short, stable digest of a document's text, to recognise it when it is opened again. */
function digest(text) {
  let hash = 0x811c9dc5;
  for (let index = 0; index < text.length; ++index) {
    hash ^= text.charCodeAt(index);
    hash = Math.imul(hash, 0x01000193) >>> 0;
  }
  return `${text.length}:${hash.toString(16)}`;
}

/** Move commands through an edit: those after it shift by the lines it adds, and it and they become pending. */
function shift(commands, changes) {
  let result = commands;
  for (const change of changes) {
    const { start, end } = change.range;
    const delta = change.text.split(/\r\n|\r|\n/).length - 1 - (end.line - start.line);
    result = result.map(command => {
      const range = command.range;
      if (range.end.line < start.line) return command;
      const moved = line => ({ line: line.line + delta, character: line.character });
      if (range.start.line > end.line) return { range: { start: moved(range.start), end: moved(range.end) }, state: states.pending };
      return { range: { start: range.start, end: { line: Math.max(range.start.line, range.end.line + delta), character: 0 } }, state: states.pending };
    });
  }
  return result;
}

/**
 * The gutter regions of a document of [lineCount] lines: each command's state
 * from its first line to the line before the next command, so that the whole
 * document is covered, the first from the top and the last to the end. Once a
 * document has failed, the commands after the failed one, which never ran,
 * are [blocked]. Without command states for this version, the document's own
 * state covers it all.
 */
function regions(entry, version, lineCount) {
  if (!entry) return [];
  const last = Math.max(0, lineCount - 1);
  const commands = entry.commandsVersion === version && entry.commands?.length
    ? [...entry.commands].sort((a, b) => a.range.start.line - b.range.start.line) : undefined;
  const current = entry.version === version;
  // Why a failed document was never checked, as the server says, or why a command after a failure was not.
  const held = current && entry.state === states.failed && entry.reason ? { reason: entry.reason.message } : {};
  if (!commands) {
    const state = current ? entry.state : entry.state && states.pending;
    if (!state) return [];
    return [{ state, start: 0, end: last, ...held }];
  }
  const failedDocument = current && entry.state === states.failed;
  let failedLine;
  return commands.map((command, index) => {
    const start = index === 0 ? 0 : Math.min(command.range.start.line, last);
    const next = commands[index + 1]?.range.start.line;
    const end = Math.min(last, Math.max(start, next === undefined ? last : next - 1));
    if (command.state === states.failed) {
      failedLine ??= command.range.start.line;
      return { state: states.failed, start, end, ...held };
    }
    if (failedDocument && failedLine !== undefined && command.state === states.pending) {
      return { state: states.blocked, start, end, reason: `Not checked, since the command at line ${failedLine + 1} failed.` };
    }
    return { state: command.state, start, end };
  });
}

/**
 * A status's tally of the imports its check has loaded, if it gives a valid
 * one: {checked, total}, the theories being checked that it names,
 * [current], earliest begun first, and how many [more] it does not name.
 */
function importTally(imports) {
  if (!(count(imports?.checked) && count(imports?.total) && imports.checked <= imports.total)) return undefined;
  const current = Array.isArray(imports.current) ? imports.current.filter(name => typeof name === 'string' && name) : [];
  return { checked: imports.checked, total: imports.total, current, more: count(imports.more) ? imports.more : 0 };
}

/**
 * A status's account of how far its check has discovered the theories its
 * document imports, before it knows them all, if it gives a valid one:
 * [read] of the [found] theories named so far, and the one read [latest].
 */
function discoveryTally(discovery) {
  if (!(count(discovery?.read) && count(discovery?.found) && discovery.read <= discovery.found)) return undefined;
  const latest = typeof discovery.latest === 'string' && discovery.latest ? discovery.latest : undefined;
  return { read: discovery.read, found: discovery.found, latest };
}

/** Whether two accounts of discovery, either possibly absent, say the same. */
function sameDiscovery(a, b) {
  if (!a || !b) return a === b;
  return a.read === b.read && a.found === b.found && a.latest === b.latest;
}

/** Whether two tallies, either possibly absent, say the same. */
function sameTally(a, b) {
  if (!a || !b) return a === b;
  return a.checked === b.checked && a.total === b.total && a.more === b.more
    && a.current.length === b.current.length && a.current.every((name, index) => name === b.current[index]);
}

/** The settled states, whose verdict an outdated theory keeps. */
const verdicts = new Set(verdictStates);

class CheckingModel {
  constructor() {
    /**
     * Open (and once open) documents: {version, state, commands,
     * commandsVersion, digest, open}, the last [verdict] reached on the
     * text, the version a local edit has [edited] and moved the commands
     * for, until the server's new generation for it, and while it waits,
     * the document it is [queuedBehind], or how far its check has
     * discovered its imports, [discovery], or the [imports] it has loaded so
     * far.
     */
    this.documents = new Map();
    /**
     * Every theory a server reported: {state, imports, confirmed}, and for
     * an [outdated] theory its last [verdict] and the import that [changed],
     * if not its own file.
     */
    this.theories = new Map();
    this.listeners = new Set();
    /** What [save] last returned, and the URIs whose part of it may since have changed. */
    this.persisted = { theories: {}, documents: {} };
    this.unsaved = new Set();
  }

  /** Hear which URIs changed: [listener(uris)]. Returns a disposable. */
  onDidChange(listener) {
    this.listeners.add(listener);
    return { dispose: () => this.listeners.delete(listener) };
  }

  changed(uris) {
    if (!uris.length) return;
    for (const uri of uris) this.unsaved.add(uri);
    for (const listener of this.listeners) listener(uris);
  }

  document(uri) {
    if (!this.documents.has(uri)) this.documents.set(uri, { open: true });
    return this.documents.get(uri);
  }

  /** A document is open at [version] with text of [textDigest]: its last command states apply again if the text is the same. */
  opened(uri, version, textDigest) {
    const entry = this.document(uri);
    const same = entry.digest === textDigest;
    entry.open = true; entry.digest = textDigest;
    if (!same) { entry.commands = undefined; entry.commandsVersion = undefined; entry.state = undefined; entry.verdict = undefined; }
    else if (entry.commands) entry.commandsVersion = version;
    if (entry.version !== version) { entry.version = version; if (!same) entry.state = undefined; }
    this.changed([uri]);
  }

  /**
   * Whether [message] is no older than what [entry] last heard: generations
   * count afresh in each server session, so one from another session is newer.
   */
  static order(entry, message) {
    if (entry.session !== message.session || !Number.isSafeInteger(entry.generation)) return 1;
    return Math.sign(message.generation - entry.generation);
  }

  /**
   * A [graded/status] notification for the document's current version, from
   * server session [message.session]. A new generation for the version a
   * local edit made is that edit's, whose commands [edited] has already
   * moved; any other, as when an import changed, makes every command of the
   * version pending.
   */
  status(message) {
    const entry = this.document(message.uri);
    const order = CheckingModel.order(entry, message);
    if (order < 0) return;
    const newer = order > 0;
    if (newer && entry.commands && entry.commandsVersion === message.version) {
      if (entry.edited === message.version) entry.edited = undefined;
      else entry.commands = entry.commands.map(command => ({ ...command, state: states.pending }));
    }
    // Pausing stops the check where it is: nothing waits or runs until it resumes.
    if (message.state === states.paused && entry.commands && entry.commandsVersion === message.version) {
      entry.commands = entry.commands.map(command => [states.checking, states.ahead, states.pending].includes(command.state) ? { ...command, state: states.paused } : command);
    }
    if (verdicts.has(message.state)) entry.verdict = message.state;
    const queuedBehind = message.state === states.pending && typeof message.queuedBehind === 'string' ? message.queuedBehind : undefined;
    // A pending document's imports may still be loading, by the check an edit of its text superseded.
    const loading = [states.checking, states.pending].includes(message.state);
    let imports = loading ? importTally(message.imports) : undefined;
    let discovery = loading && !imports ? discoveryTally(message.discovery) : undefined;
    // A check's status that says nothing of its imports keeps the account it last gave.
    const same = !newer && entry.version === message.version && entry.state === message.state;
    if (same && message.state === states.checking && message.imports === undefined && message.discovery === undefined) {
      imports = entry.imports; discovery = entry.discovery;
    }
    if (same && entry.reason?.message === message.reason?.message && entry.queuedBehind === queuedBehind
      && sameTally(entry.imports, imports) && sameDiscovery(entry.discovery, discovery)) return;
    entry.version = message.version; entry.session = message.session; entry.generation = message.generation; entry.state = message.state;
    entry.reason = message.reason; entry.queuedBehind = queuedBehind; entry.imports = imports; entry.discovery = discovery;
    this.changed([message.uri]);
  }

  /** A [graded/progress] notification for the document's current version, from server session [message.session]. */
  progress(message) {
    const entry = this.document(message.uri);
    if (CheckingModel.order(entry, message) < 0) return;
    entry.session = message.session; entry.generation = message.generation;
    entry.commands = message.commands; entry.commandsVersion = message.version;
    if (entry.version !== message.version) entry.version = message.version;
    this.changed([message.uri]);
  }

  /**
   * An edit to the text at [version]: what it touches and what follows is
   * pending until the server reports. The new text's digest is taken only
   * once a verdict on it is reached ([settled]).
   */
  edited(uri, version, changes) {
    const entry = this.document(uri);
    entry.state = states.pending; entry.version = version; entry.digest = undefined; entry.edited = version;
    if (entry.commands) { entry.commands = shift(entry.commands, changes); entry.commandsVersion = version; }
    this.changed([uri]);
  }

  /** The text of an open document's [version], whose verdict has been reached, has digest [textDigest]. */
  settled(uri, version, textDigest) {
    const entry = this.documents.get(uri);
    if (entry?.open && entry.version === version) entry.digest = textDigest;
  }

  /** A document is closed: its command states are kept for its text, and its file's state is now its theory's. */
  closed(uri) {
    const entry = this.documents.get(uri);
    if (!entry) return;
    entry.open = false; entry.version = undefined;
    // Only a settled result describes the text when it is opened again.
    if (unsettled.has(entry.state) || entry.commands?.some(command => unsettled.has(command.state))) {
      entry.commands = undefined; entry.state = undefined;
    }
    this.changed([uri]);
  }

  /**
   * A [graded/theories] notification: the states that changed, [outdated]
   * with the verdict a theory keeps, and [unchecked] for a theory the server
   * no longer knows.
   */
  report(theories) {
    this.importerIndex = undefined;
    const uris = [];
    for (const theory of theories) {
      const before = this.theories.get(theory.uri);
      if (theory.state === states.unchecked) { if (before) { this.theories.delete(theory.uri); uris.push(theory.uri); } continue; }
      const imports = Array.isArray(theory.imports) ? theory.imports : [];
      const after = { state: theory.state, imports, confirmed: true };
      if (theory.state === states.outdated) {
        after.verdict = verdicts.has(theory.verdict) ? theory.verdict : undefined;
        after.changed = typeof theory.changed === 'string' ? theory.changed : undefined;
      }
      if (before?.confirmed && before.state === after.state && before.verdict === after.verdict
        && before.changed === after.changed && same(before.imports, imports)) continue;
      this.theories.set(theory.uri, after);
      uris.push(theory.uri);
    }
    this.changed(uris);
  }

  /**
   * The server of the files [predicate] selects has gone: its verdicts stand,
   * unconfirmed, until a server reports them again, and what it was still
   * checking, or had paused or queued, is [stopped].
   */
  serverGone(predicate) {
    const uris = [];
    for (const [uri, theory] of this.theories) if (predicate(uri)) theory.confirmed = false;
    for (const [uri, entry] of this.documents) {
      if (!entry.open || !predicate(uri)) continue;
      const commands = entry.commands?.some(command => unsettled.has(command.state));
      if (!unsettled.has(entry.state) && !commands) continue;
      if (unsettled.has(entry.state)) entry.state = states.stopped;
      if (commands) entry.commands = entry.commands.map(command => unsettled.has(command.state) ? { ...command, state: states.stopped } : command);
      uris.push(uri);
    }
    this.changed(uris);
  }

  /**
   * Another checker serves the files [predicate] selects: nothing an earlier
   * one decided about them stands, open or closed.
   */
  discard(predicate) {
    this.importerIndex = undefined;
    const uris = [];
    for (const uri of [...this.theories.keys()]) if (predicate(uri)) { this.theories.delete(uri); uris.push(uri); }
    for (const [uri, entry] of [...this.documents]) {
      if (!predicate(uri)) continue;
      if (entry.open) this.documents.set(uri, { open: true, version: entry.version, digest: entry.digest });
      else this.documents.delete(uri);
      uris.push(uri);
    }
    this.changed([...new Set(uris)]);
  }

  /**
   * A theory file changed on disk. A server that knows the theory reports
   * what follows; a verdict no server has confirmed, as one restored from an
   * earlier session, is outdated by it, and so is every such verdict that
   * imports it, directly or not.
   */
  fileChanged(uri) {
    // Its stamp has changed, even where its state has not.
    this.unsaved.add(uri);
    const importers = this.importers();
    const changed = [];
    const outdate = (target, because) => {
      const theory = this.theories.get(target);
      if (!theory || theory.confirmed || !verdicts.has(theory.state)) return;
      this.theories.set(target, { state: states.outdated, imports: theory.imports, confirmed: false, verdict: theory.state, changed: because });
      changed.push(target);
      for (const importer of importers.get(target) ?? []) outdate(importer, target);
    };
    outdate(uri);
    for (const importer of importers.get(uri) ?? []) outdate(importer, uri);
    this.changed(changed);
  }

  /** Each URI's importers, worked out once for as long as no theory's imports change. */
  importers() {
    if (this.importerIndex) return this.importerIndex;
    const index = new Map();
    for (const [importer, theory] of this.theories) {
      for (const target of theory.imports) {
        if (index.has(target)) index.get(target).push(importer);
        else index.set(target, [importer]);
      }
    }
    this.importerIndex = index;
    return index;
  }

  /** A file's state: its open document's, else its theory's, else undefined (not yet checked). */
  fileState(uri) {
    const entry = this.documents.get(uri);
    if (entry?.open && entry.state) return entry.state;
    return this.theories.get(uri)?.state;
  }

  /** Every URI with a known state: the documents opened and the theories reported. */
  known() { return [...new Set([...this.documents.keys(), ...this.theories.keys()])]; }

  /**
   * The state the explorer shows for a file: an open document being checked
   * again keeps its last verdict until the new one arrives, so that typing
   * does not make it blink.
   */
  shownState(uri) {
    const entry = this.documents.get(uri);
    const state = this.fileState(uri);
    return entry?.open && (state === states.pending || state === states.checking) && entry.verdict ? entry.verdict : state;
  }

  /** Whether a file's state is one a running server has reported, rather than one kept from an earlier session or server. */
  confirmed(uri) {
    const entry = this.documents.get(uri);
    return entry?.open && entry.state ? true : this.theories.get(uri)?.confirmed !== false;
  }

  /** What the server last said of a file's theory, if anything. */
  theory(uri) { return this.theories.get(uri); }

  /** The gutter regions of an open document at [version]. */
  regions(uri, version, lineCount) { return regions(this.documents.get(uri), version, lineCount); }

  /** Why the server never checked a document's [version], if it says: {kind: held or crashed, message}. */
  reason(uri, version) {
    const entry = this.documents.get(uri);
    return entry?.version === version && entry.state === states.failed ? entry.reason : undefined;
  }

  /**
   * What a document's [version] waits for, as its server last said: the URI
   * of the document whose check it is [queuedBehind], how far a check of it
   * has discovered its imports, [discovery], {read, found, latest}, or the
   * [imports] it has loaded, {checked, total, current, more}.
   */
  waiting(uri, version) {
    const entry = this.documents.get(uri);
    return entry?.version === version
      ? { queuedBehind: entry.queuedBehind, discovery: entry.discovery, imports: entry.imports } : {};
  }

  /** The command states known for a document's [version], if any. */
  commands(uri, version) {
    const entry = this.documents.get(uri);
    return entry?.commandsVersion === version ? entry.commands : undefined;
  }

  /**
   * What lasts across a reload: settled and outdated theory states with the
   * stamp [stamp(uri)] gives, {checker, file} (undefined skips the theory,
   * as for an unsaved buffer), and settled command states by text digest,
   * which need the same stamps throughout their import closure. Only the
   * URIs that changed since the last save are stamped again; the result is
   * always the whole of what is kept.
   */
  save(stamp) {
    const { theories, documents } = this.persisted;
    for (const uri of this.unsaved) {
      delete theories[uri]; delete documents[uri];
      const theory = this.theories.get(uri);
      const at = theory && !unsettled.has(theory.state) ? stamp(uri) : undefined;
      if (at) {
        theories[uri] = { state: theory.state, imports: theory.imports, checker: at.checker, stamp: at.file,
          ...(theory.state === states.outdated ? { verdict: theory.verdict, changed: theory.changed } : {}) };
      }
      const entry = this.documents.get(uri);
      if (entry?.digest && entry.commands && verdicts.has(entry.state) && !entry.commands.some(command => unsettled.has(command.state))) {
        documents[uri] = { digest: entry.digest, state: entry.state, commands: entry.commands };
      }
    }
    this.unsaved.clear();
    return this.persisted;
  }

  /**
   * Take up what [save] kept, unconfirmed, for the theories whose checker
   * [stamp(uri)] still gives: as it was while its file, and everything it
   * imports, has the stamp it was saved with, and outdated otherwise. Nothing
   * a server has already reported is replaced.
   */
  restore(saved, stamp) {
    if (!saved || typeof saved !== 'object') return;
    this.importerIndex = undefined;
    const theories = saved.theories || {};
    const stamps = new Map();
    const stamped = uri => { if (!stamps.has(uri)) stamps.set(uri, stamp(uri)); return stamps.get(uri); };
    const valid = new Map();
    const holds = (uri, seen = new Set()) => {
      if (valid.has(uri)) return valid.get(uri);
      if (seen.has(uri)) return false;
      seen.add(uri);
      const theory = theories[uri];
      const result = !!theory && verdicts.has(theory.state) && stamped(uri)?.file === theory.stamp
        && stamped(uri)?.checker === theory.checker && (theory.imports || []).every(target => holds(target, seen));
      valid.set(uri, result);
      return result;
    };
    // What still holds is saved as it was; what is outdated is saved anew.
    const uris = [];
    const kept = [];
    for (const [uri, theory] of Object.entries(theories)) {
      if (this.theories.has(uri) || !theory || stamped(uri)?.checker !== theory.checker) continue;
      const imports = Array.isArray(theory.imports) ? theory.imports : [];
      if (holds(uri)) {
        this.theories.set(uri, { state: theory.state, imports, confirmed: false });
        kept.push(uri);
      } else {
        const verdict = theory.state === states.outdated ? theory.verdict : theory.state;
        if (!verdicts.has(verdict)) continue;
        const changed = theory.state === states.outdated ? theory.changed
          : stamped(uri)?.file === theory.stamp ? imports.find(target => !holds(target)) : undefined;
        this.theories.set(uri, { state: states.outdated, imports, confirmed: false, verdict, changed });
      }
      uris.push(uri);
    }
    for (const [uri, entry] of Object.entries(saved.documents || {})) {
      if (this.documents.has(uri) || !holds(uri) || typeof entry?.digest !== 'string' || !Array.isArray(entry.commands)) continue;
      this.documents.set(uri, { open: false, digest: entry.digest, state: entry.state, commands: entry.commands });
      this.persisted.documents[uri] = entry;
    }
    this.changed(uris);
    for (const uri of kept) { this.persisted.theories[uri] = theories[uri]; this.unsaved.delete(uri); }
  }
}

function same(a, b) { return a.length === b.length && a.every((value, index) => value === b[index]); }

module.exports = { CheckingModel, digest, regions, shift };
