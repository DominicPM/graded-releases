'use strict';

/**
 * The mathematical symbols the Symbols view offers and the abbreviations that
 * type them. mathematical-symbols.py generates mathematical-symbols.json from
 * its table: each symbol once, with a short description, its Unicode name
 * and the names that `\name` expands to, and the categories, each a list of
 * sections of symbols. A symbol may appear in several sections and is still
 * one entry. Every abbreviation name is letters only, except subscripts and
 * superscripts, `\_x` and `\^x`, which expand as soon as their character is
 * typed.
 */

const palette = require('./mathematical-symbols.json');

/** Each symbol's entry: `{ symbol, name, unicode, abbreviations }`. */
const symbols = Object.freeze(Object.fromEntries(Object.entries(palette.symbols).map(([symbol, entry]) =>
  [symbol, Object.freeze({ symbol, ...entry, abbreviations: Object.freeze([...entry.abbreviations]) })])));

/** The categories in the order the view lists them, each with its sections and all its symbols. */
const categories = Object.freeze(palette.categories.map(({ category, sections }) => {
  const resolved = sections.map(({ section, symbols: members }) =>
    Object.freeze({ section, symbols: Object.freeze(members.map(symbol => symbols[symbol])) }));
  return Object.freeze({ category, sections: Object.freeze(resolved), symbols: Object.freeze([...new Set(resolved.flatMap(section => section.symbols))]) });
}));

module.exports = { palette, symbols, categories };
