'use strict';

/**
 * TeX typeset as SVG for hover Markdown, which cannot show mathematics
 * itself: each formula becomes an image whose source is a data URI. MathJax
 * loads on first use, and each result is kept for its formula, mode, colour
 * and size. The generated site typesets with the same MathJax, and takes
 * each formula's MathML too, for assistive technology.
 *
 * Each formula is typeset from the same state, whatever was typeset before
 * it: TeX cannot define macros here, and equation numbers and labels start
 * afresh with each formula.
 */

let typesetter;

/** Where MathJax looks for the New Computer Modern alphabets it loads on demand. */
const alphabetPrefix = '@mathjax/mathjax-newcm-font/js/svg/dynamic/';

/**
 * Every alphabet of the font, each required by a literal name so that the
 * bundle, which ships without `node_modules`, contains them all: a formula
 * may use any of them, and one left out would show its TeX as code.
 */
const alphabets = {
  'PUA': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/PUA.js'),
  'accents': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/accents.js'),
  'accents-b-i': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/accents-b-i.js'),
  'arabic': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/arabic.js'),
  'arrows': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/arrows.js'),
  'braille': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/braille.js'),
  'braille-d': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/braille-d.js'),
  'calligraphic': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/calligraphic.js'),
  'cherokee': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/cherokee.js'),
  'cyrillic': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/cyrillic.js'),
  'cyrillic-ss': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/cyrillic-ss.js'),
  'devanagari': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/devanagari.js'),
  'double-struck': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/double-struck.js'),
  'fraktur': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/fraktur.js'),
  'greek': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/greek.js'),
  'greek-ss': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/greek-ss.js'),
  'hebrew': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/hebrew.js'),
  'latin': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/latin.js'),
  'latin-b': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/latin-b.js'),
  'latin-bi': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/latin-bi.js'),
  'latin-i': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/latin-i.js'),
  'marrows': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/marrows.js'),
  'math': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/math.js'),
  'monospace': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/monospace.js'),
  'monospace-ex': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/monospace-ex.js'),
  'monospace-l': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/monospace-l.js'),
  'mshapes': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/mshapes.js'),
  'phonetics': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/phonetics.js'),
  'phonetics-ss': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/phonetics-ss.js'),
  'sans-serif': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif.js'),
  'sans-serif-b': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif-b.js'),
  'sans-serif-bi': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif-bi.js'),
  'sans-serif-ex': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif-ex.js'),
  'sans-serif-i': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif-i.js'),
  'sans-serif-r': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/sans-serif-r.js'),
  'script': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/script.js'),
  'shapes': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/shapes.js'),
  'symbols': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/symbols.js'),
  'symbols-b-i': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/symbols-b-i.js'),
  'variants': () => require('@mathjax/mathjax-newcm-font/js/svg/dynamic/variants.js'),
};

/**
 * MathJax, loaded on first use. Without its package, which the bundle
 * includes and a source checkout installs with `npm ci`, this throws an
 * error naming it, never one that reads as invalid TeX.
 */
function load() {
  if (typesetter) return typesetter;
  let mathjax;
  try {
    ({ mathjax } = require('@mathjax/src/js/mathjax.js'));
  } catch (error) {
    if (error?.code !== 'MODULE_NOT_FOUND') throw error;
    throw new Error('MathJax (@mathjax/src) is not installed; run npm ci in editors/vscode');
  }
  // The font loads less common alphabets, such as blackboard bold and
  // calligraphic letters, through MathJax's loader when a formula first
  // needs them.
  mathjax.asyncLoad = name => {
    const alphabet = name.startsWith(alphabetPrefix) && alphabets[name.slice(alphabetPrefix.length).replace(/\.js$/, '')];
    if (!alphabet) throw new Error(`MathJax asked for ${name}, which is not a New Computer Modern alphabet`);
    return alphabet();
  };
  mathjax.asyncIsSynchronous = true;
  const { TeX } = require('@mathjax/src/js/input/tex.js');
  const { SVG } = require('@mathjax/src/js/output/svg.js');
  const { liteAdaptor } = require('@mathjax/src/js/adaptors/liteAdaptor.js');
  const { RegisterHTMLHandler } = require('@mathjax/src/js/handlers/html.js');
  require('@mathjax/src/js/input/tex/action/ActionConfiguration.js');
  require('@mathjax/src/js/input/tex/ams/AmsConfiguration.js');
  require('@mathjax/src/js/input/tex/amscd/AmsCdConfiguration.js');
  require('@mathjax/src/js/input/tex/bbox/BboxConfiguration.js');
  require('@mathjax/src/js/input/tex/boldsymbol/BoldsymbolConfiguration.js');
  require('@mathjax/src/js/input/tex/braket/BraketConfiguration.js');
  require('@mathjax/src/js/input/tex/bussproofs/BussproofsConfiguration.js');
  require('@mathjax/src/js/input/tex/cancel/CancelConfiguration.js');
  require('@mathjax/src/js/input/tex/cases/CasesConfiguration.js');
  require('@mathjax/src/js/input/tex/centernot/CenternotConfiguration.js');
  require('@mathjax/src/js/input/tex/color/ColorConfiguration.js');
  require('@mathjax/src/js/input/tex/colortbl/ColortblConfiguration.js');
  require('@mathjax/src/js/input/tex/configmacros/ConfigMacrosConfiguration.js');
  require('@mathjax/src/js/input/tex/empheq/EmpheqConfiguration.js');
  require('@mathjax/src/js/input/tex/enclose/EncloseConfiguration.js');
  require('@mathjax/src/js/input/tex/extpfeil/ExtpfeilConfiguration.js');
  require('@mathjax/src/js/input/tex/gensymb/GensymbConfiguration.js');
  require('@mathjax/src/js/input/tex/mathtools/MathtoolsConfiguration.js');
  require('@mathjax/src/js/input/tex/mhchem/MhchemConfiguration.js');
  require('@mathjax/src/js/input/tex/physics/PhysicsConfiguration.js');
  require('@mathjax/src/js/input/tex/tagformat/TagFormatConfiguration.js');
  require('@mathjax/src/js/input/tex/textcomp/TextcompConfiguration.js');
  require('@mathjax/src/js/input/tex/textmacros/TextMacrosConfiguration.js');
  require('@mathjax/src/js/input/tex/unicode/UnicodeConfiguration.js');
  require('@mathjax/src/js/input/tex/units/UnitsConfiguration.js');
  require('@mathjax/src/js/input/tex/upgreek/UpgreekConfiguration.js');
  require('@mathjax/src/js/input/tex/verb/VerbConfiguration.js');
  const { STATE } = require('@mathjax/src/js/core/MathItem.js');
  const { SerializedMmlVisitor } = require('@mathjax/src/js/core/MmlTree/SerializedMmlVisitor.js');
  const packages = ['base', 'action', 'ams', 'amscd', 'bbox', 'boldsymbol', 'braket', 'bussproofs',
    'cancel', 'cases', 'centernot', 'color', 'colortbl', 'configmacros', 'empheq', 'enclose', 'extpfeil', 'gensymb', 'mathtools',
    'mhchem', 'physics', 'tagformat', 'textcomp', 'textmacros', 'unicode', 'units', 'upgreek', 'verb'];
  const adaptor = liteAdaptor();
  RegisterHTMLHandler(adaptor);
  // Direct MathJax use needs every supported extension loaded explicitly.
  // Deliberately omit the run-time loaders and packages that turn invalid TeX
  // into output. The HTML extensions are omitted because source TeX must not
  // set links, styles, classes or element IDs in hovers or generated pages.
  // The definition packages (newcommand, begingroup) are omitted so that no
  // formula changes how a later one is read. Semantic brackets come from
  // stmaryrd, which MathJax lacks.
  const macros = { llbracket: String.raw`\mathopen{⟦}`, rrbracket: String.raw`\mathclose{⟧}` };
  const tex = new TeX({ packages, macros, formatError: (_jax, error) => { throw error; } });
  // An inline formula is one picture, never split where a line may break:
  // a page's text flows around it as around a word.
  const svg = new SVG({ fontCache: 'local', linebreaks: { inline: false } });
  const document = mathjax.document('', { InputJax: tex, OutputJax: svg });
  const serialise = new SerializedMmlVisitor();
  const convert = (source, options) => {
    tex.reset();
    return document.convert(source, options);
  };
  typesetter = {
    svg: (source, display) => adaptor.innerHTML(convert(source, { display })),
    mathml: (source, display) => serialise.visitTree(convert(source, { display, end: STATE.COMPILED })),
  };
  return typesetter;
}

/**
 * The formula as an SVG element whose ink is `currentColor` and whose
 * dimensions are in `ex`, so that it takes the colour and size of the text
 * around it. Invalid TeX throws.
 */
function typeset(tex, display) {
  return load().svg(tex, display);
}

/** The formula as a MathML `<math>` element, for assistive technology. Invalid TeX throws. */
function mathml(tex, display) {
  return load().mathml(tex, display);
}

const cache = new Map();
const limit = 256;

/**
 * The formula as a `data:image/svg+xml` URI drawn in `colour`, with MathJax's
 * `ex` dimensions converted at `exPixels` pixels each; `null` if it is not
 * valid TeX. Throws, remembering nothing, when MathJax cannot be loaded.
 */
function render(tex, display, colour, exPixels) {
  load();
  const key = `${display ? 'display' : 'inline'}|${colour}|${exPixels}|${tex}`;
  if (cache.has(key)) {
    const value = cache.get(key);
    cache.delete(key);
    cache.set(key, value);
    return value;
  }
  let value;
  try {
    const svg = typeset(tex, display)
      .replaceAll('currentColor', colour)
      .replace(/(width|height)="(-?[0-9.]+)ex"/g, (_, dimension, size) => `${dimension}="${(Number(size) * exPixels).toFixed(2)}px"`);
    value = `data:image/svg+xml;base64,${Buffer.from(svg, 'utf8').toString('base64')}`;
  } catch {
    value = null;
  }
  cache.set(key, value);
  if (cache.size > limit) cache.delete(cache.keys().next().value);
  return value;
}

module.exports = { load, mathml, render, typeset };
