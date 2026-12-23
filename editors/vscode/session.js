'use strict';

/**
 * The language clients, one per workspace folder: starting them, following
 * their crashes and restarts, and the checking generations and document
 * states each server reports. All proof semantics live in the server.
 */
const launch = require('./server-launch');
const { states } = require('./media/protocol');
const { protocolVersion, notifications, requests, heartbeatRequest, readChecks, readTheories } = require('./server-protocol');

/**
 * How often a server's executable is looked at, and how a silent server is
 * detected: a cheap request is sent every [every] milliseconds, and the server
 * is called silent if it has not answered within [patience]. All in milliseconds.
 */
const watching = Object.freeze({ executable: 5000, every: 30000, patience: 30000 });

/** The LSP errors of a request that was cancelled, by its sender or the
 * server, and of one whose generation the server has superseded. */
const errorCodes = Object.freeze({ requestCancelled: -32800, contentModified: -32801 });

/** A path's characters as a glob matches them literally. */
const literal = text => [...text].map(character => '*?{}[],'.includes(character) ? `[${character}]` : character).join('');

/**
 * Glob segments matching every name except those of [trie], whose nodes
 * map each next character to a node and mark where a name ends; [whole]
 * leaves out the empty name, which no path segment has.
 */
function otherNames(trie, whole = true) {
  const alternatives = trie.end || whole ? [] : [''];
  const next = Object.keys(trie.children);
  // A class cannot hold a closing bracket or a backslash, and a hyphen
  // written first is not a range; a name beginning with either of the
  // first two is then simply not left out.
  const excluded = next.filter(character => !']\\'.includes(character))
    .sort((a, b) => (b === '-') - (a === '-')).join('');
  alternatives.push(excluded ? `[!${excluded}]*` : '?*');
  for (const character of next) {
    for (const rest of otherNames(trie.children[character], false)) alternatives.push(literal(character) + rest);
  }
  return alternatives;
}

/**
 * The glob of the theories beneath [folder] that none of the folders
 * [nested], each strictly beneath it, holds. VS Code gives a document to
 * its innermost workspace folder, and so does this, so that each theory
 * reaches one server. Paths use forward slashes.
 */
function theoryPattern(folder, nested = []) {
  const root = literal(folder);
  if (!nested.length) return `${root}/**/*.grd`;
  // The nested folders as a tree of path segments, '' marking a folder.
  const tree = {};
  for (const path of nested) {
    let node = tree;
    for (const segment of path.slice(folder.length + 1).split('/')) node = node[segment] ??= {};
    node[''] = {};
  }
  const alternatives = [];
  const walk = (prefix, node) => {
    if (node['']) return;
    alternatives.push(`${prefix}*.grd`);
    const trie = { children: {} };
    for (const name of Object.keys(node)) {
      let at = trie;
      for (const character of name) at = at.children[character] ??= { children: {} };
      at.end = true;
    }
    for (const other of otherNames(trie)) alternatives.push(`${prefix}${other}/**/*.grd`);
    for (const [name, child] of Object.entries(node)) walk(`${prefix}${literal(name)}/`, child);
  };
  walk('', tree);
  return `${root}/{${alternatives.join(',')}}`;
}

class Sessions {
  /**
   * [hooks] hear what the servers report: [status] and [progress] carry a
   * current document's notifications, with the [session] that sent them,
   * since each server session counts generations afresh, and [status] also
   * the status that it replaces; [theories] every
   * theory's state that changed, with URIs as VS Code writes them;
   * [invalidated] a new checking generation; [forgotten] a server whose
   * reports are all withdrawn, as when it stops or its folder is removed;
   * [checks] how far a folder's server has checked the closed theories asked
   * for, {done, total};
   * [started] a server starting with resolved settings, as it first starts
   * or comes back by itself; [restarted] a server that came back by itself;
   * [lost] a server that stopped with the message to show in its place;
   * [health] a folder's server being found silent, answering again, or
   * running an executable that has since been rebuilt; and [middleware] is
   * the language client middleware. [timers] are the setTimeout and
   * clearTimeout to use.
   */
  constructor(vscode, client, output, notify, hooks, timers = { setTimeout, clearTimeout }) {
    this.vscode = vscode;
    this.client = client;
    this.output = output;
    this.notify = notify;
    this.hooks = hooks;
    this.timers = timers;
    this.sessions = new Map();
    this.failures = new Map();
    // What each started server is doing, for Setup Diagnostics.
    this.conditions = new Map();
    // Each folder's server executable as last seen, to notice a rebuild.
    this.watches = new Map();
    // The folders whose server executable has been rebuilt since it started, with the new build.
    this.rebuilt = new Map();
    // The folders whose server has not answered a request in time.
    this.silent = new Set();
    this.generations = new Map();
    this.states = new Map();
    this.sequence = 0;
    this.disposed = false;
    // The language client's own error notifications would repeat, without a
    // remedy, what the extension reports once with one, such as a server
    // that cannot start or restart. Its messages go to the output channel,
    // at their own levels, and its notifications nowhere.
    const detail = (message, data) => data instanceof Error ? `${message}\n${data.message}`
      : typeof data === 'string' && data ? `${message}\n${data}` : message;
    this.LanguageClient = class extends client.LanguageClient {
      error(message, data) { this.outputChannel.error(detail(message, data)); }
      warn(message, data) { this.outputChannel.warn(detail(message, data)); }
      info(message, data) { this.outputChannel.info(detail(message, data)); }
      debug(message, data) { this.outputChannel.debug(detail(message, data)); }
    };
  }

  /**
   * The glob of the theories a folder's server is given: every theory
   * beneath the folder, including one outside the theory root, since the
   * server explains why such a file cannot be checked, but none that a
   * nested workspace folder holds.
   */
  patternOf(folder) {
    const path = uri => uri.fsPath.replaceAll('\\', '/');
    const root = path(folder.uri);
    return theoryPattern(root, (this.vscode.workspace.workspaceFolders || []).map(other => path(other.uri))
      .filter(other => other.startsWith(root + '/')));
  }

  /**
   * Stop each server whose folder now encloses other workspace folders than
   * when it started, so that it starts again for the theories now its own.
   */
  async regroup() {
    await Promise.all([...this.sessions].map(async ([key, starting]) => {
      const session = await starting;
      if (session && this.sessions.get(key) === starting && session.pattern !== this.patternOf(session.folder)) await this.stop(key);
    }));
  }

  /** The workspace folder a document is checked in, as a key. */
  keyOf(document) { return this.vscode.workspace.getWorkspaceFolder(document.uri)?.uri.toString(); }

  /** What a folder's server is doing, or why it is not running, in words. */
  describe(key) {
    const failure = this.failure(key);
    if (failure) return `${failure.status}: ${failure.message}`;
    const condition = this.conditions.get(key);
    if (!condition) return 'not started; it starts when a theory of this folder is opened';
    if (condition.state !== 'running') return condition.state;
    const notes = [this.silent.has(key) && 'not responding', this.rebuilt.has(key) && 'its executable has been rebuilt since it started'].filter(Boolean);
    return `running, speaking proof protocol ${condition.protocol}${notes.length ? `; ${notes.join('; ')}` : ''}`;
  }

  /** Whether a folder's server has not answered in time. */
  unresponsive(key) { return this.silent.has(key); }

  /** The build of a folder's server executable if it has been rebuilt since the server started. */
  rebuiltBuild(key) { return this.rebuilt.get(key); }

  /** The identity and cache reported by this folder's current server. */
  runtime(key) { return this.conditions.get(key)?.runtime; }

  /** Whether a folder's server has been started, whether or not it is running now. */
  started(key) { return this.sessions.has(key); }

  /** Why a folder's server is not running, if it was given up on. */
  failure(key) { return key === undefined ? undefined : this.failures.get(key); }

  /** The newest checking generation a folder's server has reported. */
  generation(key) { return this.generations.get(key) ?? -1; }

  /** Accept a notification only from the newest checking generation. */
  acceptGeneration(key, message) {
    if (!Number.isSafeInteger(message?.generation) || message.generation < 0) return false;
    const latest = this.generation(key);
    if (message.generation < latest) return false;
    if (message.generation > latest) {
      this.generations.set(key, message.generation);
      this.hooks.invalidated(key);
    }
    return true;
  }

  /** The last status the server reported for a document's current version. */
  state(document) {
    const saved = this.states.get(document.uri.toString());
    return saved?.version === document.version ? saved.state : states.pending;
  }

  /** The running session for a document, or an explanation of why there is none. */
  async require(document) {
    const session = await this.clientFor(document);
    if (session) return session;
    const key = this.keyOf(document);
    throw new Error(key ? this.failures.get(key)?.message || 'The Graded server is not running. Run Graded: Restart Server.'
      : 'The theory is outside the open workspace. Open its workspace to check it.');
  }

  clientFor(document) {
    const { vscode } = this;
    const folder = vscode.workspace.getWorkspaceFolder(document.uri);
    if (!folder) return Promise.resolve(undefined);
    const key = folder.uri.toString();
    // A stopped server stays stopped until Graded: Restart Server.
    if (this.failures.has(key)) return Promise.resolve(undefined);
    if (this.sessions.has(key)) return this.sessions.get(key);
    const { State, CloseAction, ErrorAction } = this.client;
    const sessionId = ++this.sequence;
    const settings = launch.folderSettings(vscode, folder, line => this.output.info(line));
    const { command, root } = settings;
    let args;
    try { args = launch.serverArguments(settings); } catch (error) {
      // A setting the server cannot start with is reported once, like a failed start.
      this.unavailable(key, 'invalid settings', `${error.message} Correct it, then run Graded: Restart Server.`);
      return Promise.resolve(undefined);
    }
    this.hooks.started(key, settings);
    this.watch(key, folder, settings);
    this.output.info(`Starting Graded: workspace=${folder.uri.fsPath}; configured server=${JSON.stringify(settings.configured)}; executable=${command}`);
    const watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(root, '**/*.grd'));
    const pattern = this.patternOf(folder);
    // Crashes are counted here rather than by the language client, so that a
    // server that is given up on is shown as stopped, not as restarting.
    const restarts = launch.restartPolicy();
    let stopReason;
    // The client is restarting by itself; the Stopped state it passes through says nothing new.
    let restarting = false;
    const client = new this.LanguageClient(`graded-${sessionId}`, 'Graded',
      { command, args, options: { cwd: folder.uri.fsPath } },
      { documentSelector: [{ scheme: 'file', language: 'graded', pattern }],
        workspaceFolder: folder, outputChannel: this.output, synchronize: { fileEvents: watcher },
        // A failed initialisation stops the server and is reported as a failed start.
        initializationFailedHandler: () => false,
        errorHandler: {
          error: (_error, _message, count) => {
            if (count && count <= 3) return { action: ErrorAction.Continue };
            stopReason = 'The connection to the Graded server kept failing, so the server was stopped.';
            return { action: ErrorAction.Shutdown, handled: true };
          },
          closed: () => {
            if (restarts.restart()) { restarting = true; return { action: CloseAction.Restart, handled: true }; }
            stopReason = `The Graded server crashed ${restarts.limit + 1} times within ${restarts.window / 60000} minutes, so it was not restarted.`;
            return { action: CloseAction.DoNotRestart, handled: true };
          }
        },
        middleware: this.hooks.middleware });
    const current = () => this.sessions.get(key) === starting;
    const opened = uri => vscode.workspace.textDocuments.find(open => open.uri.toString() === uri);
    const subscriptions = [
      client.onNotification(notifications.status, message => {
        if (!current() || !this.acceptGeneration(key, message)) return;
        if (opened(message.uri)?.version !== message.version) return;
        const before = this.states.get(message.uri);
        this.states.set(message.uri, message);
        this.hooks.status({ ...message, session: session.id }, before);
      }),
      client.onNotification(notifications.progress, message => {
        if (!current() || !this.acceptGeneration(key, message) || !Array.isArray(message?.commands)
            || opened(message.uri)?.version !== message.version) return;
        this.hooks.progress({ ...message, session: session.id });
      }),
      client.onNotification(notifications.checks, message => {
        const checks = readChecks(message);
        if (current() && checks) this.hooks.checks(key, checks);
      }),
      client.onNotification(notifications.theories, message => {
        const theories = readTheories(message);
        if (!current() || !this.acceptGeneration(key, message) || !theories) return;
        const uri = value => vscode.Uri.parse(value).toString();
        this.hooks.theories({ generation: message.generation,
          theories: theories
            .map(theory => ({ uri: uri(theory.uri), state: theory.state, verdict: theory.verdict,
              changed: typeof theory.changed === 'string' ? uri(theory.changed) : undefined,
              imports: Array.isArray(theory.imports) ? theory.imports.filter(value => typeof value === 'string').map(uri) : [] })) });
      })
    ];
    // The language client restarts a crashed server by itself. The new process
    // counts generations from zero again, so everything learned from the old
    // one is discarded and the session receives a fresh identity.
    const session = { client, watcher, subscriptions, id: sessionId, key, folder, pattern, isCurrent: current };
    let wasRunning = false;
    let retiring = false;
    // The server's own protocol, if it is one this extension cannot speak.
    const mismatch = () => {
      const version = client.initializeResult?.capabilities.experimental?.gradedProofProtocol;
      return client.initializeResult && version !== protocolVersion ? launch.protocolMismatch(command, version, protocolVersion) : undefined;
    };
    this.conditions.set(key, { state: 'starting' });
    session.subscriptions.push(client.onDidChangeState(event => {
      if (!current() || this.disposed || retiring) return;
      const restartInProgress = restarting && event.newState === State.Stopped;
      if (event.newState === State.Stopped) restarting = false;
      if (event.newState === State.Running) {
        // The executable can be rebuilt between a crash and the client's own restart.
        const wrong = wasRunning ? mismatch() : undefined;
        if (wrong) {
          retiring = true;
          this.retire(session);
          this.sessions.set(key, Promise.resolve(undefined));
          client.stop().catch(error => this.output.error(String(error)));
          this.unavailable(key, 'server unavailable', wrong);
          return;
        }
        const initialized = client.initializeResult;
        const experimental = initialized?.capabilities.experimental;
        const runtime = experimental?.gradedRuntime;
        this.conditions.set(key, { state: 'running', protocol: experimental?.gradedProofProtocol,
          runtime: runtime && { ...runtime, build: initialized.serverInfo?.version } });
        this.applyTrace(session);
        // A server that came back by itself runs whatever executable is there now.
        if (this.rebuilt.get(key) === initialized?.serverInfo?.version) this.rebuilt.delete(key);
        this.heartbeat(session);
        if (wasRunning) { session.id = ++this.sequence; this.hooks.started(key, settings); this.hooks.restarted(key); }
        wasRunning = true;
      } else if (event.newState === State.Stopped && wasRunning && (stopReason || (event.oldState === State.Starting && !restartInProgress))) {
        // Given up after repeated crashes, or a restart that failed to start.
        this.stopped(key, stopReason || 'The Graded server could not be restarted.');
      } else if (event.oldState === State.Running) {
        this.silent.delete(key);
        this.forget(key);
        this.conditions.set(key, { state: 'restarting after it stopped unexpectedly' });
        this.hooks.lost(key, 'The Graded server stopped unexpectedly and is restarting.');
      }
    }));
    // Install the session before start can synchronously emit state changes.
    const starting = Promise.resolve().then(() => client.start()).then(() => {
      const wrong = mismatch();
      if (wrong) {
        retiring = true;
        client.stop().catch(error => this.output.error(String(error)));
        throw Object.assign(new Error(wrong), { started: true });
      }
      return session;
    }).catch(error => {
      this.retire(session);
      if (current() && !this.disposed) {
        // Retain the failed promise until an explicit retry. Cursor movement
        // must not spawn another process or repeat the same error notification.
        this.unavailable(key, 'server unavailable', error.started ? error.message : launch.startupFailure(command, error));
      }
      return undefined;
    });
    this.sessions.set(key, starting);
    return starting;
  }

  /**
   * Forget the proof generations and document states reported by a server.
   * [contains] selects the folder's documents by URI; a removed folder needs
   * it, since its documents no longer belong to any workspace folder.
   */
  forget(key, contains = uri => this.vscode.workspace.textDocuments.some(document =>
    document.uri.toString() === uri && this.keyOf(document) === key)) {
    this.generations.delete(key);
    for (const uri of [...this.states.keys()]) if (contains(uri)) this.states.delete(uri);
    this.hooks.forgotten(key, contains);
  }

  /** Record why a folder's server could not start, and say so once. */
  unavailable(key, status, message) {
    this.failures.set(key, { status, message });
    this.conditions.delete(key);
    this.silent.delete(key); this.rebuilt.delete(key);
    this.output.error(message);
    this.hooks.lost(key, message);
    Promise.resolve(this.notify('Error', message, 'Restart Server', 'Show Setup Diagnostics'))
      .then(choice => {
        if (choice === 'Restart Server') return this.vscode.commands.executeCommand('graded.restartServer', key);
        if (choice === 'Show Setup Diagnostics') return this.vscode.commands.executeCommand('graded.setupDiagnostics');
        return undefined;
      })
      .catch(error => this.output.error(String(error)));
  }

  /** Stop looking at a folder's server executable, and forget what that found. */
  unwatch(key) {
    const watch = this.watches.get(key);
    if (watch) this.timers.clearTimeout(watch.timer);
    this.watches.delete(key);
    this.rebuilt.delete(key);
    this.silent.delete(key);
  }

  /**
   * Look at the executable a folder's server was started from, every few
   * seconds, for as long as the folder's server is wanted: whether it is
   * running or was given up on, since a server built after a failed start
   * is the remedy that failure asked for. A new executable that has stopped
   * changing, so that the build that wrote it has finished, is acted on by
   * [replaced].
   */
  watch(key, folder, settings) {
    this.unwatch(key);
    const file = launch.watchedExecutable(settings, folder.uri.fsPath);
    if (!file) return;
    const watch = { file, looked: false, settled: undefined, seen: undefined, tried: undefined, timer: undefined };
    this.watches.set(key, watch);
    const current = () => this.watches.get(key) === watch && !this.disposed;
    const poll = async () => {
      const stamp = await launch.fileStamp(file);
      if (!current()) return;
      // The first look is of the executable the server starts with.
      if (!watch.looked) { watch.looked = true; watch.settled = stamp; }
      else if (stamp !== undefined && stamp === watch.seen && stamp !== watch.settled && stamp !== watch.tried) {
        watch.tried = stamp;
        await this.replaced(key, watch, stamp, folder).catch(error => this.output.warn(`Server executable: ${error.message || error}`));
      }
      if (!current()) return;
      watch.seen = stamp;
      watch.timer = this.timers.setTimeout(poll, watching.executable);
    };
    watch.timer = this.timers.setTimeout(poll, 0);
  }

  /**
   * A folder's server executable has been replaced. A server that is not
   * running is started again with it, with a notice saying so. A running
   * server is compared by build with the new executable, which reports it
   * with --version: the same build is nothing to do, and another is offered
   * as a restart, or performed with a notice under graded.autoRestartOnRebuild.
   */
  async replaced(key, watch, stamp, folder) {
    const restart = () => this.vscode.commands.executeCommand('graded.restartServer', key);
    if (this.failures.has(key)) {
      watch.settled = stamp;
      this.output.info(`The Graded server executable ${watch.file} appeared or changed; starting the server again.`);
      Promise.resolve(this.notify('Information', 'The Graded server was built. Starting it again.')).catch(error => this.output.error(String(error)));
      await restart();
      return;
    }
    const running = this.conditions.get(key);
    if (running?.state !== 'running') { watch.tried = undefined; return; }
    const build = await launch.executableBuild(watch.file);
    if (!this.watches.has(key) || this.watches.get(key) !== watch) return;
    watch.settled = stamp;
    if (build === running.runtime?.build) return;
    if (this.rebuilt.get(key) === build) return;
    this.rebuilt.set(key, build);
    this.output.info(`The Graded server executable ${watch.file} was rebuilt (build ${build}); the server running is build ${running.runtime?.build ?? 'unknown'}.`);
    this.hooks.health(key);
    if (this.vscode.workspace.getConfiguration('graded', folder.uri).get('autoRestartOnRebuild', false)) {
      Promise.resolve(this.notify('Information', 'The Graded server was rebuilt. Restarting it to use the new build.')).catch(error => this.output.error(String(error)));
      await restart();
      return;
    }
    Promise.resolve(this.notify('Information', 'The Graded server was rebuilt. Restart it to check with the new build.', 'Restart Server'))
      .then(choice => { if (choice === 'Restart Server') return restart(); return undefined; })
      .catch(error => this.output.error(String(error)));
  }

  /**
   * Ask a running server something cheap, now and then, and say when it does
   * not answer in time: a server stuck in a loop still has a process, so
   * nothing else would tell. It is called silent until its next reply. Any
   * answer, even an error, shows the server alive; its death is the language
   * client's to report.
   */
  heartbeat(session) {
    const { key } = session;
    this.timers.clearTimeout(session.beat);
    // A server that came back by itself starts a new chain of beats, and the old one ends.
    const epoch = session.epoch = (session.epoch ?? 0) + 1;
    const beat = () => {
      if (this.disposed || !session.isCurrent() || session.epoch !== epoch) return;
      let answered = false;
      const late = this.timers.setTimeout(() => {
        if (answered || !session.isCurrent() || this.silent.has(key)) return;
        this.silent.add(key);
        this.output.warn(`The Graded server has not answered for ${watching.patience / 1000} seconds.`);
        this.hooks.health(key);
        Promise.resolve(this.notify('Warning', `The Graded server has not answered for ${watching.patience / 1000} seconds. It may be busy with a large check; restart it if it stays silent.`, 'Restart Server'))
          .then(choice => { if (choice === 'Restart Server') return this.vscode.commands.executeCommand('graded.restartServer', key); return undefined; })
          .catch(error => this.output.error(String(error)));
      }, watching.patience);
      const done = () => {
        answered = true;
        this.timers.clearTimeout(late);
        if (this.silent.delete(key)) this.hooks.health(key);
        if (session.isCurrent() && !this.disposed && session.epoch === epoch) session.beat = this.timers.setTimeout(beat, watching.every);
      };
      Promise.resolve(session.client.sendRequest(heartbeatRequest, { query: '' })).then(done, done);
    };
    session.beat = this.timers.setTimeout(beat, watching.every);
  }

  /** Forget a document's state, when it is edited or closed. */
  forgetDocument(uri) { this.states.delete(uri); }

  /** Show a server that will not come back by itself as stopped, with the way to start it. */
  stopped(key, reason) {
    const message = `${reason} Run Graded: Restart Server to start it again; the Graded output channel has its messages.`;
    this.failures.set(key, { status: 'server stopped', message });
    this.conditions.delete(key);
    this.silent.delete(key); this.rebuilt.delete(key);
    this.output.error(message);
    this.forget(key);
    this.hooks.lost(key, message);
    Promise.resolve(this.notify('Error', message, 'Restart Server'))
      .then(choice => { if (choice === 'Restart Server') return this.vscode.commands.executeCommand('graded.restartServer', key); })
      .catch(error => this.output.error(String(error)));
  }

  retire(session) {
    session.watcher.dispose();
    this.timers.clearTimeout(session.beat);
    session.beat = undefined;
    for (const subscription of session.subscriptions) subscription.dispose();
  }

  /** Stop a session's server. One that will not stop in time is only logged, since whatever asked is starting afresh. */
  async shutdown(session) {
    this.retire(session);
    try { await session.client.stop(); } catch (error) { this.output.warn(`Stopping the Graded server: ${error.message || error}`); }
  }

  /** Stop a folder's server, if any, and forget everything about it. */
  async stop(key) {
    const starting = this.sessions.get(key);
    this.sessions.delete(key);
    this.failures.delete(key);
    this.conditions.delete(key);
    this.unwatch(key);
    this.forget(key);
    const session = await starting;
    if (session) await this.shutdown(session);
  }

  /**
   * Stop a removed folder's server and forget everything about it, so that a
   * server started when the folder is added again counts generations afresh.
   */
  remove(folder, contains) {
    const key = folder.uri.toString();
    const starting = this.sessions.get(key);
    this.sessions.delete(key);
    this.failures.delete(key);
    this.conditions.delete(key);
    this.unwatch(key);
    this.forget(key, contains);
    starting?.then(session => session && this.shutdown(session)).catch(error => this.output.error(String(error)));
  }

  async stopAll() {
    this.disposed = true;
    for (const key of [...this.watches.keys()]) this.unwatch(key);
    await Promise.all([...this.sessions.values()].map(async starting => {
      const session = await starting;
      if (session) await this.shutdown(session);
    }));
    this.sessions.clear();
  }

  /**
   * Log a server's messages as graded.trace.server says. The language client
   * would read a setting named after its id, which here is unique to each
   * server, so the setting is applied to it directly.
   */
  applyTrace(session) {
    const value = this.vscode.workspace.getConfiguration('graded', session.folder.uri).get('trace.server', 'off');
    Promise.resolve(session.client.setTrace(this.client.Trace.fromString(value)))
      .catch(error => this.output.warn(`Trace: ${error.message || error}`));
  }

  /** Apply a changed graded.trace.server to every server that has started. */
  async retrace() {
    await Promise.all([...this.sessions.values()].map(async starting => {
      const session = await starting;
      if (session) this.applyTrace(session);
    }));
  }

  /**
   * Ask the server of each theory's folder to check the closed [theories],
   * each {uri, name}, by name and in the order given. The result says why
   * each one that will not be checked was refused, as `name: reason`.
   */
  async checkTheories(theories) {
    const refused = [];
    const refuse = (name, error) => { refused.push(`${name}: ${error.message || error}`); };
    const asked = new Map();
    for (const { uri, name } of theories) {
      try {
        const session = await this.require({ uri: this.vscode.Uri.parse(uri) });
        if (!asked.has(session)) asked.set(session, []);
        asked.get(session).push(name);
      } catch (error) { refuse(name, error); }
    }
    await Promise.all([...asked].map(async ([session, names]) => {
      try {
        const reply = await session.client.sendRequest(requests.check, { names });
        for (const { name, message } of reply?.refused ?? []) refuse(name, message);
      } catch (error) { for (const name of names) refuse(name, error); }
    }));
    return refused;
  }

  /** Withdraw the closed theories each of the folders [keys] has been asked to check. */
  async cancelChecks(keys) {
    await Promise.all(keys.map(async key => {
      const session = await this.sessions.get(key);
      if (session) await session.client.sendRequest(requests.checkCancel, {});
    }));
  }

  /** The source locations of a declaration, by its canonical kind and name. */
  async definition(document, kind, name) {
    const session = await this.require(document);
    const locations = await session.client.sendRequest(requests.definition, {
      textDocument: { uri: document.uri.toString() }, kind, name });
    const { vscode } = this;
    return (locations || []).map(location => new vscode.Location(vscode.Uri.parse(location.uri),
      new vscode.Range(location.range.start.line, location.range.start.character, location.range.end.line, location.range.end.character)));
  }
}

module.exports = { Sessions, errorCodes, theoryPattern };
