// @ts-check
'use strict';

/**
 * Where checking states are kept between sessions: one file in the
 * workspace's storage directory. A library names each URI thousands of times
 * as an import, so the file holds each URI and checker once, in tables, and
 * theories refer to them by position.
 */
const fs = require('node:fs');
const path = require('node:path');
const { states } = require('./media/protocol');

const format = 1;

/** A table that gives each distinct value its position. */
function table() {
  const positions = new Map();
  const values = [];
  const place = value => {
    if (!positions.has(value)) { positions.set(value, values.length); values.push(value); }
    return positions.get(value);
  };
  return { values, place };
}

/** [saved], as CheckingModel.save gives it, in the form of the file. */
function encode(saved) {
  const uris = table();
  const checkers = table();
  const theories = Object.entries(saved.theories).map(([uri, theory]) => [uris.place(uri), theory.state, checkers.place(theory.checker), theory.stamp,
    theory.imports.map(uris.place), ...(theory.state === states.outdated ? [theory.verdict, theory.changed === undefined ? null : uris.place(theory.changed)] : [])]);
  return { format, uris: uris.values, checkers: checkers.values, theories, documents: saved.documents };
}

/** What [encode] made, or undefined for anything else. */
function decode(data) {
  if (data?.format !== format || !Array.isArray(data.uris) || !Array.isArray(data.checkers) || !Array.isArray(data.theories)) return undefined;
  const theories = {};
  for (const [uri, state, checker, stamp, imports, verdict, changed] of data.theories) {
    theories[data.uris[uri]] = { state, checker: data.checkers[checker], stamp, imports: imports.map(index => data.uris[index]),
      ...(state === states.outdated ? { verdict, changed: changed === null ? undefined : data.uris[changed] } : {}) };
  }
  return { theories, documents: data.documents ?? {} };
}

class CheckingStore {
  /** The store in [directory]; what goes wrong reading or writing it is told to [warn], since checking does not depend on it. */
  constructor(directory, warn) {
    this.directory = directory;
    this.file = path.join(directory, 'checking.json');
    this.warn = warn;
    this.writing = Promise.resolve();
  }

  /** What was last saved, if it can be read; reading is asynchronous, so as not to hold up the extension host as it starts. */
  async load() {
    let text;
    try { text = await fs.promises.readFile(this.file, 'utf8'); } catch (error) {
      if (error.code !== 'ENOENT') this.warn(`Checking states: ${error.message}`);
      return undefined;
    }
    try { return decode(JSON.parse(text)); } catch (error) { this.warn(`Checking states: ${error.message}`); return undefined; }
  }

  /** Replace the file, whole or not at all, after any write still in progress. */
  save(saved) {
    const text = JSON.stringify(encode(saved));
    const temporary = `${this.file}.tmp`;
    this.writing = this.writing.then(async () => {
      await fs.promises.mkdir(this.directory, { recursive: true });
      await fs.promises.writeFile(temporary, text);
      await fs.promises.rename(temporary, this.file);
    }).catch(error => this.warn(`Checking states: ${error.message}`));
    return this.writing;
  }
}

module.exports = { CheckingStore, encode, decode };
