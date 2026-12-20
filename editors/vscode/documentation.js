'use strict';

/**
 * Documentation from the server, made ready to show: hover and completion
 * Markdown for the editor, and HTML for a view's tooltip.
 */
const { validTerm } = require('./proof-model');
const { declaration, rewrite } = require('./hover-markdown');

/**
 * TeX typeset for hover Markdown; see maths.js. MathJax is a bundle of its
 * own, required with the first formula shown rather than when the extension
 * starts.
 */
function typeset(tex, display, colour, exPixels) {
  return require('./maths').render(tex, display, colour, exPixels);
}

/**
 * What [vscode] needs to present documentation; rendering problems go to
 * [warn]; [foreground()] is the active theme's editor text colour, if known.
 */
function createDocumentation(vscode, warn, foreground = () => undefined) {
  /**
   * The text colour and size maths is typeset in, from the theme and editor:
   * the theme's own text colour, or, where its files cannot be read, the
   * default themes' colour for its kind.
   */
  function mathsStyle() {
    const colour = foreground()
      || { 1: '#1f1f1f', 2: '#cccccc', 3: '#ffffff', 4: '#000000' }[vscode.window.activeColorTheme.kind] || '#808080';
    // An ex, the unit MathJax measures in, is about half the font size.
    return { colour, exPixels: vscode.workspace.getConfiguration('editor').get('fontSize', 14) / 2 };
  }

  /**
   * Hover and completion Markdown from the server, with its mathematics
   * typeset in the theme's text colour and its references made into links
   * that open the declaration. Only that command may run from the result.
   */
  function markdown(content, document, position) {
    if (typeof content?.value !== 'string') return content;
    const { colour, exPixels } = mathsStyle();
    const at = { line: position.line, character: position.character };
    const value = rewrite(content.value, {
      maths: (tex, display) => typeset(tex, display, colour, exPixels),
      link: (kind, name) => `command:graded.openEntity?${encodeURIComponent(JSON.stringify([
        { uri: document.uri.toString(), position: at, kind, name }]))}`
    });
    const markdown = new vscode.MarkdownString(value);
    markdown.isTrusted = { enabledCommands: ['graded.openEntity'] };
    markdown.supportHtml = false;
    return markdown;
  }

  /**
   * A declaration for a view's tooltip: its signature, which the view sets
   * as terms, and its documentation as HTML the view sanitises, with maths
   * typeset as images and references as graded-entity links, which the view
   * turns back into declaration requests, and the terms the server parsed
   * its inline code spans as, which the view sets in their place. Without VS
   * Code's Markdown renderer the view shows the Markdown as text.
   */
  async function html(value, kind, name, codeSpans) {
    const { signature, documentation: source } = declaration(value, kind, name);
    if (!source) return { signature };
    const { colour, exPixels } = mathsStyle();
    const markdown = rewrite(source, {
      maths: (tex, display) => typeset(tex, display, colour, exPixels),
      link: (kind, name) => `graded-entity:${kind}/${encodeURIComponent(name)}`
    });
    try {
      const rendered = await vscode.commands.executeCommand('markdown.api.render', markdown);
      if (typeof rendered === 'string') return { signature, html: rendered,
        codeSpans: Array.isArray(codeSpans) && codeSpans.every(entry => entry === null || validTerm(entry)) ? codeSpans : [] };
    } catch (error) { warn(`Documentation rendering: ${error.message || error}`); }
    return { signature, text: markdown };
  }

  return { markdown, html };
}

module.exports = { createDocumentation };
