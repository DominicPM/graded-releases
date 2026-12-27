'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { execFile } = require('node:child_process');

/** The command that builds Graded in its checkout, which every message about a missing or stale server names. */
const buildCommand = 'opam exec -- make build';

/** A setting with ${workspaceFolder} replaced by the workspace directory. */
function expand(value, workspace) {
  return String(value ?? '').trim().replaceAll('${workspaceFolder}', workspace);
}

/** A command name stays for PATH lookup; a relative path resolves against the workspace. */
function resolveCommand(value, workspace) {
  const command = expand(value, workspace);
  return !path.isAbsolute(command) && /[/\\]/.test(command) ? path.resolve(workspace, command) : command;
}

/**
 * Where a workspace build of the server would be: the build of the workspace
 * itself and of its nearest enclosing Dune project, in the order they are
 * preferred.
 */
function buildCandidates(workspace) {
  const candidates = [];
  for (let directory = path.resolve(workspace); ; directory = path.dirname(directory)) {
    const project = fs.existsSync(path.join(directory, 'dune-project'));
    if (directory === path.resolve(workspace) || project) candidates.push(path.join(directory, '_build', 'default', 'bin', 'graded_lsp.exe'));
    if (project || path.dirname(directory) === directory) return candidates;
  }
}

/**
 * Prefer a workspace build or its nearest enclosing Dune project's build,
 * and otherwise graded_lsp on PATH. Only when no build is found are the
 * places looked in passed to [trace], since that is when they explain
 * something.
 */
function serverCommand(configured, workspace, trace = () => {}) {
  if (expand(configured, workspace)) return resolveCommand(configured, workspace);
  const attempts = [];
  for (const built of buildCandidates(workspace)) {
    try {
      fs.accessSync(built, fs.constants.X_OK);
      if (fs.statSync(built).isFile()) return built;
      attempts.push(`${built}: not a file`);
    } catch (error) { attempts.push(`${built}: ${error.message}`); }
  }
  for (const attempt of attempts) trace(`Server discovery: ${attempt}`);
  return 'graded_lsp';
}

/**
 * The executable a command runs: a path as it is, and a bare name as found
 * on [environment]'s PATH, with Windows' executable extensions; undefined
 * when there is none.
 */
function executablePath(command, environment = process.env, platform = process.platform) {
  const executable = file => {
    try { fs.accessSync(file, fs.constants.X_OK); return fs.statSync(file).isFile(); } catch (_) { return false; }
  };
  if (/[/\\]/.test(command)) return executable(command) ? command : undefined;
  const windows = platform === 'win32';
  const search = (windows ? environment.Path ?? environment.PATH : environment.PATH) ?? '';
  const extensions = windows ? ['', ...(environment.PATHEXT ?? '.EXE;.CMD;.BAT;.COM').split(';')] : [''];
  for (const directory of search.split(windows ? ';' : ':').filter(Boolean)) {
    for (const extension of extensions) {
      const file = path.join(directory, command + extension);
      if (executable(file)) return file;
    }
  }
  return undefined;
}

/**
 * The file whose replacement means a new server: the executable [settings]
 * run, or, where none is found, the build of the enclosing Dune project
 * that automatic discovery would use once it exists, so that a server built
 * after a failed start is noticed.
 */
function watchedExecutable(settings, workspace) {
  const found = executablePath(settings.command);
  if (found) return found;
  if (/[/\\]/.test(settings.command)) return settings.command;
  return settings.configured ? undefined : buildCandidates(workspace).at(-1);
}

/** The size and modification time of a file, as a string that changes when it is replaced; undefined if there is no such file. */
async function fileStamp(file) {
  try {
    const stat = await fs.promises.stat(file);
    return stat.isFile() ? `${stat.mtimeMs}:${stat.size}` : undefined;
  } catch (_) { return undefined; }
}

/**
 * The build stamp an executable reports for itself, which is also the
 * `serverInfo.version` its server gives when it starts; rejects when it
 * cannot be run or says nothing recognisable.
 */
function executableBuild(file) {
  return new Promise((resolve, reject) => {
    execFile(file, ['--version'], { timeout: 15000, windowsHide: true }, (error, stdout) => {
      const build = /\bbuild ([0-9a-f]{64})\b/.exec(stdout || '')?.[1];
      if (build) resolve(build);
      else reject(error || new Error(`${file} --version did not report a build`));
    });
  });
}

/**
 * The directories where the server looks for the libraries a library root
 * requires, in order, each resolved against the workspace. Throws for a
 * setting that is not a list of directory names.
 */
function libraryPath(entries, workspace) {
  if (!Array.isArray(entries) || !entries.every(entry => typeof entry === 'string')) {
    throw new Error(`The setting graded.libraryPath is ${JSON.stringify(entries)}, but it must be a list of directories.`);
  }
  return entries.map(entry => expand(entry, workspace)).filter(entry => entry !== '').map(entry => path.resolve(workspace, entry));
}

/**
 * The server a workspace runs, resolved from its settings once, so that
 * launching and Show Setup Diagnostics report the same paths. [get] reads
 * one setting with a fallback, as a VS Code configuration does.
 */
function serverSettings(get, workspace, trace = () => {}) {
  const sdk = expand(get('mlSdk', ''), workspace);
  const cache = expand(get('artefactCache', ''), workspace);
  return {
    configured: get('serverPath', ''),
    jobs: get('jobs', 0),
    memoryLimit: get('memoryLimit', null),
    artefacts: get('artefacts', 'cache'),
    artefactCache: cache ? path.resolve(workspace, cache) : undefined,
    command: serverCommand(get('serverPath', ''), workspace, trace),
    root: path.resolve(workspace, expand(get('theoryRoot', '.'), workspace) || '.'),
    libraryPath: libraryPath(get('libraryPath', []), workspace),
    ocamlc: resolveCommand(get('ocamlc', ''), workspace) || undefined,
    sdk: sdk ? path.resolve(workspace, sdk) : undefined
  };
}

/** The resolved server settings of a workspace [folder], read through VS Code's API. */
function folderSettings(vscode, folder, trace) {
  const config = vscode.workspace.getConfiguration('graded', folder.uri);
  return serverSettings((name, fallback) => config.get(name, fallback), folder.uri.fsPath, trace);
}

/** The server's command-line arguments for resolved settings. */
function serverArguments(settings) {
  const args = ['--root', settings.root];
  for (const directory of settings.libraryPath ?? []) args.push('--library-path', directory);
  if (settings.ocamlc) args.push('--ocamlc', settings.ocamlc);
  if (!Number.isSafeInteger(settings.jobs) || settings.jobs < 0) {
    throw new Error(`The setting graded.jobs is ${JSON.stringify(settings.jobs)}, but it must be a nonnegative integer (0 uses the available CPU domains).`);
  }
  if (settings.jobs > 0) args.push('--jobs', String(settings.jobs));
  if (settings.memoryLimit != null) {
    if (!Number.isSafeInteger(settings.memoryLimit) || settings.memoryLimit < 0) {
      throw new Error(`The setting graded.memoryLimit is ${JSON.stringify(settings.memoryLimit)}, but it must be a nonnegative integer in MiB or null (0 sets no budget).`);
    }
    args.push('--memory-limit', String(settings.memoryLimit));
  }
  const mode = settings.artefacts ?? 'cache';
  if (!['off', 'cache', 'verify'].includes(mode)) {
    throw new Error(`The setting graded.artefacts is ${JSON.stringify(mode)}, but it must be cache, off or verify.`);
  }
  if (settings.sdk) args.push('--ml-sdk', settings.sdk);
  // The server's own default is the cache, so the editor always states its mode.
  // Without a configured directory the server keeps its default store, in the
  // project containing the theory root, wherever the workspace folder is.
  args.push('--artefacts', mode);
  if (mode !== 'off' && settings.artefactCache) args.push('--artefact-cache', settings.artefactCache);
  return args;
}

/** Include the attempted executable and an actionable remedy in startup failures. */
function startupFailure(command, error) {
  const detail = error.message || String(error);
  const remedy = /ENOENT/.test(detail)
    ? `Build Graded with ${buildCommand} in its checkout, or set graded.serverPath to the built executable.`
    : 'Check the Graded output channel and graded.serverPath.';
  return `Could not start Graded server "${command}". ${detail}\n${remedy} Then run Graded: Restart Server.`;
}

/**
 * A server that started but speaks another version of the proof protocol,
 * with the remedy for whichever of the two is older.
 */
function protocolMismatch(command, version, expected) {
  const spoken = Number.isSafeInteger(version) ? `proof protocol ${version}` : 'no proof protocol';
  const remedy = Number.isSafeInteger(version) && version > expected
    ? 'The extension is older than the server: build it with make editor-package in the Graded checkout, install '
      + 'editors/vscode/graded-theories.vsix with Extensions: Install from VSIX, then reload the window.'
    : `The server is older than the extension: rebuild it with ${buildCommand} in its checkout, then run Graded: Restart Server.`;
  return `The Graded server "${command}" speaks ${spoken}, but this extension requires proof protocol ${expected}. ${remedy}`;
}

/**
 * Restart a crashed server at most [limit] times within [window]
 * milliseconds; [restart] records a crash and answers whether to restart.
 */
function restartPolicy(limit = 4, window = 3 * 60 * 1000, now = Date.now) {
  const crashes = [];
  return {
    limit, window,
    restart() {
      crashes.push(now());
      if (crashes.length <= limit) return true;
      if (crashes.at(-1) - crashes[0] <= window) return false;
      crashes.shift();
      return true;
    }
  };
}

/**
 * What Show Setup Diagnostics says about a workspace [folder]'s server,
 * line by line: the settings it starts with, [state], what its session says
 * of it, and [protocolVersion], the proof protocol this extension speaks.
 * [runtime] comes from the current server's initialisation response.
 */
function setupDiagnostics(vscode, folder, state, protocolVersion, runtime) {
  const settings = folderSettings(vscode, folder);
  // The executable that runs, which for a bare name is the one PATH finds.
  const { command } = settings;
  const found = executablePath(command);
  const server = found === command ? command : found ? `${command}, found at ${found}`
    : `${command}, which ${/[/\\]/.test(command) ? 'is not an executable file' : 'is not on PATH'}`;
  let launched;
  try { launched = serverArguments(settings).join(' '); } catch (error) { launched = error.message; }
  const active = [];
  if (typeof runtime?.build === 'string' && /^[0-9a-f]{64}$/.test(runtime.build)) active.push(`Running build: ${runtime.build}`);
  if (typeof runtime?.frontendIdentity === 'string' && /^[0-9a-f]{64}$/.test(runtime.frontendIdentity)) active.push(`Running frontend: ${runtime.frontendIdentity}`);
  if (runtime?.proofCache === null) active.push('Running proof cache: inactive');
  else if (typeof runtime?.proofCache === 'string') active.push(`Running proof cache: ${JSON.stringify(runtime.proofCache)}`);
  return [
    `Workspace: ${folder.uri.fsPath}`,
    `Server: ${server}`,
    `Server arguments: ${launched}`,
    `Server state: ${state}`,
    ...active,
    `Proof protocol: this extension speaks ${protocolVersion}`,
    `Theory root: ${settings.root}`,
    `Library path: ${settings.libraryPath?.length ? settings.libraryPath.join(', ') : 'GRADED_LIBRARY_PATH, then the directory holding the theory root'}`,
    `OCaml compiler: ${settings.ocamlc || 'the one that built the worker SDK'}`,
    `Theory checks: ${settings.jobs === 0 ? 'automatic (available CPU domains)' : settings.jobs}`,
    `Shared major-heap budget: ${settings.memoryLimit == null ? 'GRADED_MEMORY_LIMIT_MB, otherwise none' : settings.memoryLimit === 0 ? 'disabled' : `${settings.memoryLimit} MiB`}`,
    `Proof artefacts: ${settings.artefacts}`,
    `Proof cache: ${settings.artefactCache || 'the server default'}${settings.artefacts === 'off' ? ' (inactive)' : ''}`,
    `Worker SDK: ${settings.sdk || 'beside the server executable'}`,
    'A theory Demo.Example must be Demo/Example.grd beneath the theory root.',
    'Run Graded: Restart Server after changing these settings.'
  ];
}

module.exports = { buildCommand, buildCandidates, watchedExecutable, fileStamp, executableBuild, serverCommand, executablePath, serverSettings, folderSettings, serverArguments, startupFailure, protocolMismatch, restartPolicy,
  setupDiagnostics };
