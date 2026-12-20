'use strict';

/**
 * Typeset the mathematics of a site `graded_cli html` wrote: every
 * `<span class="tex">` and `<div class="tex display">` placeholder, holding
 * escaped TeX, becomes the SVG MathJax draws for it, hidden from assistive
 * technology, beside its MathML, which is read instead. Each formula is
 * typeset once, however many pages and popups show it: the pages, the source
 * pages under source/ among them, and the declaration cards in the shards
 * assets/cards.js, assets/cards/NAME.js and assets/cards/through/NAME.js. The glyphs a page's formulas draw are defined once, in
 * one sheet at the top of the page, and a card shard carries the glyphs of
 * its cards, which the page adds to its sheet when it loads the shard. TeX
 * that MathJax rejects is left as code and reported.
 *
 *   node src/presentation/typeset-site.js DIRECTORY [--jobs N] [--cache DIRECTORY | --no-cache] [--cache-limit MIB]
 *
 * Each formula's drawing and MathML are cached outside the site in
 * XDG_CACHE_HOME/graded/formulas (otherwise ~/Library/Caches on macOS,
 * ~/.cache elsewhere), so that a page edited since the last run typesets only
 * its new formulas. --cache overrides that directory; --no-cache disables
 * reuse. A formula not read for a month is forgotten, and beyond the cache's
 * size limit, 1024 MiB unless --cache-limit sets another, the least recently
 * read are forgotten first.
 * The exit status is 0 only when every formula was typeset; `graded_cli publish`
 * then installs the finished directory.
 */
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { performance } = require('node:perf_hooks');
const { createHash, randomBytes } = require('node:crypto');
const { isMainThread, parentPort, Worker } = require('node:worker_threads');

/** MathJax and its configuration are the editor's, so that a formula looks the same in both. */
const editor = path.resolve(__dirname, '../../editors/vscode');

const usage = 'usage: node typeset-site.js DIRECTORY [--jobs N] [--cache DIRECTORY | --no-cache] [--cache-limit MIB]';
const digest = text => createHash('sha256').update(text).digest('hex');

/** Whether a file is owned by this user alone; Windows has no POSIX owner or permission bits to ask. */
const ownedPrivately = stat => process.platform === 'win32' || (stat.uid === process.getuid() && (stat.mode & 0o077) === 0);

/** The absolute path of `file` with symlinks resolved, though the file and some of its parents may not exist yet. */
function canonicalPath(file) {
  const missing = [];
  let ancestor = path.resolve(file);
  while (!fs.existsSync(ancestor)) {
    missing.unshift(path.basename(ancestor));
    ancestor = path.dirname(ancestor);
  }
  return path.join(fs.realpathSync(ancestor), ...missing);
}

/** Replaces `file` with `text` by renaming a complete new file over it, so that a reader never sees part of it. */
function atomicWrite(file, text, mode = 0o644) {
  const temporary = `${file}.${process.pid}.${randomBytes(8).toString('hex')}.tmp`;
  let created = false;
  try {
    const descriptor = fs.openSync(temporary, 'wx', mode);
    created = true;
    try {
      fs.writeFileSync(descriptor, text);
    } finally {
      fs.closeSync(descriptor);
    }
    fs.renameSync(temporary, file);
  } finally {
    if (created) fs.rmSync(temporary, { force: true });
  }
}

const spoolPrefix = '.graded-typeset-results-';

/** Whether a process exists; one that cannot be signalled still exists. */
function running(pid) {
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return error.code !== 'ESRCH';
  }
}

/** Delete the spools of runs that were killed, which could not clear up after themselves. */
function removeAbandonedSpools(parent) {
  for (const name of fs.readdirSync(parent)) {
    if (!name.startsWith(spoolPrefix)) continue;
    const spool = path.join(parent, name);
    try {
      const stat = fs.lstatSync(spool);
      if (!stat.isDirectory() || !ownedPrivately(stat)) continue;
      const owner = Number(fs.readFileSync(path.join(spool, 'owner'), 'utf8'));
      if (Number.isSafeInteger(owner) && owner > 0 && !running(owner)) fs.rmSync(spool, { recursive: true, force: true });
    } catch {
      // A spool without an owner yet belongs to a run still starting.
    }
  }
}

/**
 * Formula results are larger than their TeX and remain useful only until the
 * pending pages have been rewritten. Keep them in one private spool file,
 * with only their locations in memory, rather than retaining the whole site's
 * SVG and MathML in the Node heap or a file per formula on the disk.
 */
function resultStore(directory) {
  const parent = fs.realpathSync(path.dirname(directory));
  removeAbandonedSpools(parent);
  const spool = fs.mkdtempSync(path.join(parent, spoolPrefix));
  fs.chmodSync(spool, 0o700);
  fs.writeFileSync(path.join(spool, 'owner'), String(process.pid), { mode: 0o600 });
  const descriptor = fs.openSync(path.join(spool, 'results'), 'wx+', 0o600);
  const locations = new Map();
  const digestLength = 64;
  let size = 0;
  return {
    put(result) {
      const payload = JSON.stringify(result);
      const record = Buffer.from(digest(payload) + payload, 'utf8');
      for (let written = 0; written < record.length; )
        written += fs.writeSync(descriptor, record, written, record.length - written, size + written);
      locations.set(result.key, { offset: size, length: record.length });
      size += record.length;
    },
    get(key) {
      const { offset, length } = locations.get(key);
      const record = Buffer.alloc(length);
      for (let read = 0; read < length; ) {
        const count = fs.readSync(descriptor, record, read, length - read, offset + read);
        if (count === 0) throw new Error(`the temporary result for ${JSON.stringify(key)} is truncated`);
        read += count;
      }
      const text = record.toString('utf8');
      const payload = text.slice(digestLength);
      const result = digest(payload) === text.slice(0, digestLength) ? JSON.parse(payload) : null;
      if (result?.key !== key) throw new Error(`the temporary result for ${JSON.stringify(key)} is invalid`);
      return result;
    },
    close() {
      fs.closeSync(descriptor);
      fs.rmSync(spool, { recursive: true, force: true });
    }
  };
}

const cacheRetention = 30 * 24 * 60 * 60 * 1000;

/**
 * An optional private store of typeset formulas, one file for each, named by
 * a digest of the typesetting software's identity and the formula; cache
 * failures never waive typesetting.
 */
function formulaCache(directory, site, limit) {
  if (directory === null) return null;
  try {
    const insideSite = candidate => candidate === site || candidate.startsWith(site + path.sep);
    if (insideSite(canonicalPath(directory))) throw new Error('cache must be outside the generated site');
    fs.mkdirSync(directory, { recursive: true, mode: 0o700 });
    const canonical = fs.realpathSync(directory);
    if (insideSite(canonical)) throw new Error('cache must be outside the generated site');
    const stat = fs.lstatSync(directory);
    if (!stat.isDirectory() || !ownedPrivately(stat)) throw new Error('cache must be a private owned directory, not a symlink');
    const mathjax = path.join(path.dirname(require.resolve('@mathjax/src/js/mathjax.js', { paths: [editor] })), '../package.json');
    const identity = digest(JSON.stringify(process.versions) + [__filename, path.join(editor, 'maths.js'),
      path.join(editor, 'package-lock.json'), mathjax].map(file => fs.readFileSync(file, 'utf8')).join('\n'));
    const file = formula => path.join(directory, `${digest(`graded-formula-v1\n${identity}\n${formula}`)}.json`);
    const sealed = (formula, result) => digest(JSON.stringify([formula, result.svg, result.glyphs, result.mathml]));
    return {
      /** The drawing, glyphs and MathML cached for a formula's key, or null. */
      get(formula) {
        try {
          const entry = file(formula);
          const stat = fs.lstatSync(entry);
          if (!stat.isFile() || !ownedPrivately(stat)) return null;
          const { schema, key, svg, glyphs, mathml, seal } = JSON.parse(fs.readFileSync(entry, 'utf8'));
          const result = { svg, glyphs, mathml };
          if (schema !== 2 || key !== formula || typeof svg !== 'string' || typeof mathml !== 'string'
            || !Array.isArray(glyphs) || seal !== sealed(formula, result)) return null;
          const now = new Date();
          fs.utimesSync(entry, now, now);
          return result;
        } catch {
          return null;
        }
      },
      put(result) {
        try {
          const { key, svg, glyphs, mathml } = result;
          atomicWrite(file(key), JSON.stringify({ schema: 2, key, svg, glyphs, mathml, seal: sealed(key, result) }), 0o600);
        } catch (error) {
          console.error(`typeset-site: could not cache a formula: ${error.message}`);
        }
      },
      /** Forget formulas unread for a month, then the least recently read beyond the size limit. */
      forgetUnused() {
        const oldest = Date.now() - cacheRetention;
        const kept = [];
        for (const name of fs.readdirSync(directory)) {
          if (!/\.(json|tmp)$/.test(name)) continue;
          try {
            const entry = path.join(directory, name);
            const stat = fs.lstatSync(entry);
            if (!stat.isFile() || !ownedPrivately(stat)) continue;
            if (stat.mtimeMs < oldest) fs.rmSync(entry, { force: true });
            else kept.push({ entry, read: stat.mtimeMs, size: stat.size });
          } catch {
            // Another run may be using the cache; what remains goes next time.
          }
        }
        let size = kept.reduce((total, kept) => total + kept.size, 0);
        kept.sort((left, right) => left.read - right.read || (left.entry < right.entry ? -1 : 1));
        for (const { entry, size: bytes } of kept) {
          if (size <= limit) break;
          try {
            fs.rmSync(entry, { force: true });
          } catch {
            // As above.
          }
          size -= bytes;
        }
      }
    };
  } catch (error) {
    console.error(`typeset-site: formula cache disabled: ${error.message}`);
    return null;
  }
}

const entities = { lt: '<', gt: '>', quot: '"', '#39': "'", amp: '&' };
const unescape = text => text.replace(/&(lt|gt|quot|#39|amp);/g, (_, entity) => entities[entity]);

const placeholder = /<(span|div) class="tex( display)?">([^<]*)<\/\1>/g;

/** A flat copy of text taken from a page: V8 slices long substrings, and a slice keeps its whole page alive. */
const detached = text => Buffer.from(text, 'utf8').toString('utf8');

/** The card shards graded_cli writes: a script setting each card's HTML. */
const shardName = /^assets\/(?:parts\/(?:[2-9]|[1-9][0-9]+)\/)?(?:cards\/(?:through\/)?[^/]+|cards)\.js$/;
const shardForm = /^(window\.gradedCards=window\.gradedCards\|\|new Map\(\);for\(const \[key,html\] of )(\[[\s\S]*\])(\)window\.gradedCards\.set\(key,html\);\s*)$/;
const partRegistration = /\n(\(window\.gradedParts\|\|=new Map\(\)\)\.set\(("(?:[^"\\\r\n]|\\.)*"),(\[[^\r\n]*\])\);\n)$/;

/**
 * A formula's SVG without its glyph definitions, each use of a glyph naming
 * the page's shared definition instead, and the glyphs it uses. MathJax's
 * own bookkeeping attributes are dropped. A drawing that refers to anything
 * but glyphs keeps its definitions, renamed for the formula alone.
 */
function shareGlyphs(svg, formulaKey) {
  const glyphs = [];
  const tidy = svg.replace(/ data-(?:mml-node|latex|c)="[^"]*"/g, '')
    .replace(/ role="img"/, ' aria-hidden="true"');
  const defs = /<defs>([\s\S]*?)<\/defs>/.exec(tidy);
  const body = tidy.replace(/<defs>[\s\S]*?<\/defs>/, '');
  const shared = defs && defs[1].replace(/<path id="MJX-[0-9]+-([A-Za-z0-9-]+)" d="([^"]*)"><\/path>/g, (_, glyph, d) => {
    glyphs.push([glyph, d]);
    return '';
  }) === '';
  const rewritten = body.replace(/ xlink:href="#MJX-[0-9]+-([A-Za-z0-9-]+)"/g, (_, glyph) => ` href="#glyph-${glyph}"`)
    .replace(/ xmlns:xlink="[^"]*"/, '');
  if ((defs === null || shared) && !/MJX-|url\(#| id="/.test(rewritten)) return { svg: compact(rewritten), glyphs: defs ? glyphs : [] };
  const local = `MJX-${digest(formulaKey).slice(0, 10)}-`;
  return { svg: compact(tidy.replace(/MJX-[0-9]+-/g, local)), glyphs: [] };
}

/**
 * A formula's SVG, drawn the same, written briefly for a page: the HTML
 * parser supplies the SVG namespace; the site's stylesheet gives the
 * drawing its colour, the text's, where MathJax writes it on the root group;
 * a group without attributes gives way to what it holds; a glyph that a
 * group only translates is placed by its own coordinates; and an element
 * with no content closes itself.
 */
function compact(svg) {
  const opened = [];
  return svg
    .replace(/^<svg([^>]*?) xmlns="http:\/\/www\.w3\.org\/2000\/svg"/, '<svg$1')
    .replace(/^(<svg[^>]*?) focusable="false"/, '$1')
    .replace(/^(<svg style=")vertical-align: ([^;"]*);"/, '$1vertical-align:$2"')
    .replace(/^(<svg[^>]*>)<g stroke="currentColor" fill="currentColor" stroke-width="0"/, '$1<g')
    .replace(/<g>|<g [^>]*>|<\/g>/g, tag => {
      if (tag !== '</g>') {
        opened.push(tag === '<g>');
        return tag === '<g>' ? '' : tag;
      }
      return opened.pop() ? '' : tag;
    })
    .replace(/<g transform="translate\((-?[0-9.]+)(?:,(-?[0-9.]+))?\)"><use ([^>]*)><\/use><\/g>/g, (whole, x, y, attributes) =>
      / (?:x|y|transform)="/.test(attributes) ? whole
        : `<use ${attributes}${Number(x) !== 0 ? ` x="${x}"` : ''}${y && Number(y) !== 0 ? ` y="${y}"` : ''}></use>`)
    .replace(/<([a-z]+)([^<>]*)><\/\1>/g, '<$1$2/>');
}

/** Typeset one worker's independent share. Each worker keeps one MathJax document warm. */
function work(formulas) {
  const { mathml, typeset } = require(path.join(editor, 'maths.js'));
  return formulas.map(formula => {
    const { key, tex, display } = formula;
    try {
      const { svg, glyphs } = shareGlyphs(typeset(tex, display), key);
      const math = mathml(tex, display).replace(/ data-latex="[^"]*"/g, '').replace(/>\s+</g, '><').trim()
        .replace(/^<math xmlns="http:\/\/www\.w3\.org\/1998\/Math\/MathML"/, '<math');
      return { key, position: formula.position, svg, glyphs, mathml: math };
    } catch (error) {
      return { key, position: formula.position, page: formula.page,
        tex: formula.tex, error: String(error.message || error) };
    }
  });
}

/**
 * The parts of a generated file holding formulas, and how to put the file
 * back together from those parts, typeset, and the definitions of the
 * glyphs they use: a page is one part, and a card shard one part per card.
 */
function documentParts(name, text) {
  if (name.endsWith('.html')) {
    return {
      parts: [text],
      assemble: ([html], glyphs) => {
        if (!glyphs) return html;
        // The sheet opens the page's body, or a fragment without one.
        const body = /<body[^>]*>\n?/.exec(html);
        const sheet = `<svg id="graded-glyphs" class="glyphs" aria-hidden="true" focusable="false"><defs>${glyphs}</defs></svg>\n`;
        const at = body ? body.index + body[0].length : 0;
        return html.slice(0, at) + sheet + html.slice(at);
      }
    };
  }
  const registration = partRegistration.exec(text);
  if (registration) {
    const continuation = JSON.parse(registration[3]);
    if (name.startsWith('assets/parts/') || JSON.parse(registration[2]) !== name
      || !Array.isArray(continuation) || !continuation.length
      || !continuation.every((part, index) => part === `assets/parts/${index + 2}/${name.slice('assets/'.length)}`)) {
      throw new Error(`${name}: invalid card shard registration`);
    }
  }
  const shard = shardForm.exec(registration ? text.slice(0, registration.index + 1) : text);
  if (!shard) throw new Error(`${name}: not a card shard as graded_cli html writes them`);
  const cards = JSON.parse(shard[2]);
  return {
    parts: cards.map(card => card[1]),
    assemble: (parts, glyphs) => (glyphs ? `(window.gradedGlyphs=window.gradedGlyphs||[]).push(${JSON.stringify(glyphs)});` : '')
      + shard[1] + JSON.stringify(cards.map((card, index) => [card[0], parts[index]])) + shard[3]
      + (registration ? registration[1] : '')
  };
}

/** The site directory and options of a command line. */
function parseArguments(argv) {
  if (!argv[0]) throw new Error(usage);
  let jobs = Math.min(4, os.availableParallelism?.() ?? os.cpus().length);
  let cache = path.join(process.env.XDG_CACHE_HOME || (process.platform === 'darwin'
    ? path.join(os.homedir(), 'Library/Caches') : path.join(os.homedir(), '.cache')), 'graded/formulas');
  let cacheLimit = 1024 * 1024 * 1024;
  for (let index = 1; index < argv.length; index++) {
    if (argv[index] === '--no-cache') cache = null;
    else if (argv[index] === '--cache' && argv[index + 1] && !argv[index + 1].startsWith('--')) cache = path.resolve(argv[++index]);
    else if (argv[index] === '--jobs' && /^[1-9][0-9]*$/.test(argv[index + 1] || '')) jobs = Number(argv[++index]);
    else if (argv[index] === '--cache-limit' && /^(0|[1-9][0-9]*)$/.test(argv[index + 1] || ''))
      cacheLimit = Number(argv[++index]) * 1024 * 1024;
    else throw new Error(usage);
  }
  return { directory: argv[0], jobs, cache, cacheLimit };
}

const formulaBatchSize = 32;

/** Take one bounded batch from an iterator without materialising its remainder. */
function formulaBatch(iterator) {
  const batch = [];
  while (batch.length < formulaBatchSize) {
    const next = iterator.next();
    if (next.done) break;
    batch.push(next.value);
  }
  return batch;
}

/**
 * Typeset bounded batches on a fixed warm worker pool. Results are handed to
 * [completed] a batch at a time; neither the parent nor a worker owns a share
 * proportional to the complete site.
 */
async function typesetAll(formulas, total, jobs, completed) {
  const count = Math.min(jobs, total);
  if (count === 0) return 0;
  const iterator = formulas[Symbol.iterator]();
  if (count === 1) {
    for (;;) {
      const batch = formulaBatch(iterator);
      if (!batch.length) break;
      completed(work(batch));
    }
    return 1;
  }
  const states = Array.from({ length: count }, () => ({ worker: new Worker(__filename), closing: false }));
  await new Promise((resolve, reject) => {
    let remaining = states.length;
    let settled = false;
    const fail = error => {
      if (settled) return;
      settled = true;
      for (const state of states) void state.worker.terminate();
      reject(error);
    };
    const dispatch = state => {
      const batch = formulaBatch(iterator);
      if (batch.length) state.worker.postMessage({ formulas: batch });
      else {
        state.closing = true;
        state.worker.postMessage({ close: true });
      }
    };
    for (const state of states) {
      state.worker.on('message', message => {
        if (settled) return;
        try {
          completed(message.results);
          dispatch(state);
        } catch (error) {
          fail(error);
        }
      });
      state.worker.once('error', fail);
      state.worker.once('exit', code => {
        if (settled) return;
        if (!state.closing || code !== 0) {
          fail(new Error(`a MathJax worker stopped with status ${code}`));
          return;
        }
        remaining -= 1;
        if (remaining === 0) {
          settled = true;
          resolve();
        }
      });
      dispatch(state);
    }
  });
  return count;
}

/** A counter that says how far a long phase has got every few seconds. */
function progress(label, total) {
  const every = 5000;
  let done = 0, reported = performance.now();
  return count => {
    done += count;
    const now = performance.now();
    if (now - reported >= every && done < total) {
      reported = now;
      console.error(`typeset-site: ${label} ${done} of ${total}`);
    }
  };
}

async function main() {
  let options;
  try {
    options = parseArguments(process.argv.slice(2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 2;
    return;
  }
  const { directory, jobs } = options;
  const started = performance.now();
  const seconds = since => ((performance.now() - since) / 1000).toFixed(1);
  const cache = formulaCache(options.cache, fs.realpathSync(directory), options.cacheLimit);
  // What each page read when scanned, so that one changed meanwhile is refused.
  const scannedPages = new Map();
  console.error('typeset-site: scanning HTML pages and card shards');
  const pages = fs.readdirSync(directory, { recursive: true })
    .map(name => name.split(path.sep).join('/'))
    .filter(name => name.endsWith('.html') || shardName.test(name)).sort();
  const distinct = new Map();
  let formulas = 0;
  // Scan first and rewrite later: a generated site may be hundreds of MiB,
  // so only one page and the distinct formula table belong in memory.
  const scanned = progress('scanned', pages.length);
  for (const name of pages) {
    scanned(1);
    const file = path.join(directory, name);
    const html = fs.readFileSync(file, 'utf8');
    scannedPages.set(name, digest(html));
    for (const part of documentParts(name, html).parts) {
      for (const match of part.matchAll(placeholder)) {
        formulas += 1;
        const tex = unescape(match[3]);
        const display = Boolean(match[2]);
        const key = `${display ? 'display' : 'inline'}\n${tex}`;
        if (!distinct.has(key)) {
          const owned = detached(key);
          distinct.set(owned, { key: owned, tex: detached(tex), display, page: name, position: distinct.size });
        }
      }
    }
  }
  console.error(`typeset-site: scanned ${pages.length} pages and ${formulas} pending formula occurrences in ${seconds(started)} s; ${distinct.size} distinct, ${formulas - distinct.size} in-run reuse hits`);
  const stored = resultStore(directory);
  try {
    // A glyph is the same wherever it is drawn, so one definition serves
    // every formula that uses it. Formula drawings themselves go to disk.
    const glyphs = new Map();
    const keep = result => {
      for (const [glyph, d] of result.glyphs) {
        if (glyphs.has(glyph) && glyphs.get(glyph) !== d) throw new Error(`MathJax drew glyph ${glyph} in two ways`);
        glyphs.set(glyph, d);
      }
    };
    let restored = 0;
    if (cache) {
      for (const formula of [...distinct.values()]) {
        const hit = cache.get(formula.key);
        if (hit === null) continue;
        const result = { key: formula.key, position: formula.position, ...hit };
        stored.put(result);
        keep(result);
        distinct.delete(formula.key);
        restored += 1;
      }
      console.error(`typeset-site: restored ${restored} formulas from the persistent formula cache`);
    }
    const distinctCount = distinct.size;
    const typesetting = performance.now();
    const requestedWorkers = Math.min(jobs, distinctCount);
    console.error(`typeset-site: typesetting ${distinctCount} distinct formulas on ${requestedWorkers} workers`);
    const rejectedResults = [];
    const typesetSoFar = progress('typeset', distinctCount);
    const workers = await typesetAll(distinct.values(), distinctCount, jobs, batch => {
      typesetSoFar(batch.length);
      for (const result of batch) {
        stored.put(result);
        distinct.delete(result.key);
        if (result.error) {
          rejectedResults.push(result);
          continue;
        }
        keep(result);
        cache?.put(result);
      }
    });
    rejectedResults.sort((left, right) => left.position - right.position);
    for (const result of rejectedResults) console.error(`${result.page}: ${result.error}: ${result.tex}`);
    console.error(`typeset-site: typesetting finished in ${seconds(typesetting)} s`);
    const writing = performance.now();
    let written = 0;
    console.error(`typeset-site: rewriting ${pages.length} pages`);
    const rewritten = progress('rewrote', pages.length);
    for (const name of pages) {
      rewritten(1);
      const file = path.join(directory, name);
      const html = fs.readFileSync(file, 'utf8');
      if (digest(html) !== scannedPages.get(name)) throw new Error(`${name}: page changed during typesetting; rerun against a stable site`);
      const used = new Set();
      const { parts, assemble } = documentParts(name, html);
      // A page repeats its formulas; its own memo ends with it.
      const onPage = new Map();
      const resultOf = formulaKey => {
        if (!onPage.has(formulaKey)) onPage.set(formulaKey, stored.get(formulaKey));
        return onPage.get(formulaKey);
      };
      const typeset = parts.map(part => part.replace(placeholder, (_, element, display, escaped) => {
        const tex = unescape(escaped);
        const formulaKey = `${display ? 'display' : 'inline'}\n${tex}`;
        const rendered = resultOf(formulaKey);
        if (rendered.error) {
          return `<code class="tex-error">${escaped}</code>`;
        }
        for (const [glyph] of rendered.glyphs) used.add(glyph);
        return `<${element} class="math${display ? ' display' : ''}">${rendered.svg}${rendered.mathml}</${element}>`;
      }));
      const sheet = [...used].sort().map(glyph => `<path id="glyph-${glyph}" d="${glyphs.get(glyph)}"></path>`).join('');
      const result = assemble(typeset, sheet);
      if (result !== html) {
        atomicWrite(file, result);
        written += 1;
      }
    }
    console.error(`typeset-site: wrote ${written} pages, ${pages.length - written} unchanged from ${pages.length} pages in ${seconds(writing)} s`);
    console.error(`typeset ${formulas} formulas, ${distinctCount + restored} distinct, ${restored} restored, ${rejectedResults.length} rejected on ${workers} workers in ${seconds(started)} s total`);
    process.exitCode = rejectedResults.length > 0 ? 1 : 0;
  } finally {
    stored.close();
    cache?.forgetUnused();
  }
}

if (isMainThread) {
  main().catch(error => {
    console.error(error.stack || error);
    process.exitCode = 1;
  });
} else {
  parentPort.on('message', message => {
    if (message.close) parentPort.close();
    else parentPort.postMessage({ results: work(message.formulas) });
  });
}
