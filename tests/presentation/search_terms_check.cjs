'use strict';

// node search_terms_check.cjs SITE: check that the terms a site's search
// shards list for each entry are exactly the tokens its own site.js cuts
// that entry's statement and prose into, and that each word's first
// character lists the entry. The site's terms are cut by the OCaml
// tokenizer, the queries and texts by the browser's: they must agree on
// every character the texts use.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const site = process.argv[2];
const read = file => fs.readFileSync(path.join(site, file), 'utf8');
const window = {};
const run = file => vm.runInNewContext(read(file), { window });
run('assets/search-index.js');
run('assets/search/entries.js');
const index = { ...window.gradedSearch, entries: window.gradedSearchEntries };
const source = read('assets/site.js');
const start = source.indexOf('  const wordy = '), stop = source.indexOf('  const phrase = ');
assert.ok(start >= 0 && stop > start, 'site.js defines its tokenizer');
const { wordy, spaced } = vm.runInNewContext(`${source.slice(start, stop)}; ({ wordy, spaced })`);

const entries = index.entries.length;
for (let number = 0; number * index.text < entries; number++) run(`assets/search/text/${number}.js`);
const texts = Array.from({ length: entries }, (_, entry) => window.gradedSearchText[Math.floor(entry / index.text)][entry % index.text]);
const hex = text => Array.from(Buffer.from(text, 'utf8'), byte => byte.toString(16).padStart(2, '0')).join('');
for (const key of index.terms) run(`assets/search/terms/${hex(key)}.js`);

// Every entry's terms, and the first characters of its words, from the shards.
const listed = Array.from({ length: entries }, () => [new Set(), new Set()]);
const initials = Array.from({ length: entries }, () => [new Set(), new Set()]);
for (const key of index.terms)
  for (const [term, lists] of Object.entries(window.gradedSearchTerms[key]))
    lists.forEach((steps, which) => {
      let last = -1;
      const note = entry => (term === '' ? initials : listed)[entry][which].add(term === '' ? key : term);
      for (const step of steps) {
        if (step < 0) for (let count = 0; count < -step; count++) note(++last);
        else note(last += step);
      }
    });

let checked = 0;
const characters = new Set();
texts.forEach((text, entry) => [0, 1].forEach(which => {
  for (const character of text[which]) characters.add(character);
  const tokens = spaced(text[which]).trim().split(' ').filter(Boolean);
  const expected = new Set(tokens);
  const words = new Set(tokens.filter(token => wordy.test(token)).map(token => Array.from(token)[0]));
  const name = `entry ${entry} (${JSON.stringify(index.entries[entry][3])}) ${which ? 'prose' : 'statement'}`;
  assert.deepEqual([...listed[entry][which]].sort(), [...expected].sort(), `the terms of ${name}`);
  assert.deepEqual([...initials[entry][which]].sort(), [...words].sort(), `the word initials of ${name}`);
  checked++;
}));
console.log(JSON.stringify({ entries, texts: checked, characters: characters.size }));
