'use strict';
// A small document for running the views' real page scripts under Node: a
// tree of elements with classes, attributes, focus, bubbling events and the
// simple selectors the scripts use. Layout and styles are not modelled.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { sharedScripts } = require('../views/webview');

/** Elements focusable without a tabindex. */
const natives = new Set(['BUTTON', 'INPUT', 'TEXTAREA', 'SELECT', 'SUMMARY']);

/** Split [text] at commas outside parentheses. */
function alternatives(text) {
  const parts = [];
  let depth = 0;
  let start = 0;
  for (let index = 0; index < text.length; index++) {
    if (text[index] === '(') depth++;
    else if (text[index] === ')') depth--;
    else if (text[index] === ',' && depth === 0) { parts.push(text.slice(start, index).trim()); start = index + 1; }
  }
  return [...parts, text.slice(start).trim()];
}

class Element {
  constructor(document, tag) {
    this.ownerDocument = document;
    this.tagName = tag.toUpperCase();
    this.children = [];
    this.listeners = {};
    this.dataset = {};
    this.attributes = {};
    this.className = '';
    this.parentNode = null;
    this.style = { setProperty() {}, removeProperty() {} };
    const classes = () => this.className.split(/\s+/).filter(Boolean);
    this.classList = {
      contains: name => classes().includes(name),
      add: (...names) => { this.className = [...new Set([...classes(), ...names])].join(' '); },
      remove: (...names) => { this.className = classes().filter(name => !names.includes(name)).join(' '); },
      toggle: (name, force = !this.classList.contains(name)) => {
        if (force) this.classList.add(name); else this.classList.remove(name);
        return force;
      }
    };
  }

  append(...children) {
    for (const child of children) {
      if (child instanceof Element && child.tagName === 'FRAGMENT') { this.append(...child.children); child.children = []; continue; }
      if (child instanceof Element) { child.parentNode?.removeChild(child); child.parentNode = this; }
      this.children.push(child);
    }
  }
  removeChild(child) { this.children = this.children.filter(other => other !== child); child.parentNode = null; }
  replaceChildren(...children) {
    for (const child of this.children) if (child instanceof Element) child.parentNode = null;
    this.children = [];
    this.append(...children);
  }
  get firstChild() { return this.children[0]; }
  get parentElement() { return this.parentNode instanceof Element && this.parentNode !== this.ownerDocument ? this.parentNode : null; }
  get nextElementSibling() { return this.sibling(1); }
  get previousElementSibling() { return this.sibling(-1); }
  sibling(offset) {
    const siblings = this.parentNode?.children.filter(child => child instanceof Element) ?? [];
    return siblings[siblings.indexOf(this) + offset] ?? null;
  }
  contains(node) {
    for (let at = node; at instanceof Element; at = at.parentNode) if (at === this) return true;
    return false;
  }

  setAttribute(name, value) { this.attributes[name] = String(value); }
  getAttribute(name) { return this.attributes[name] ?? null; }
  hasAttribute(name) { return name in this.attributes; }
  removeAttribute(name) { delete this.attributes[name]; }
  /** An attribute's value as a selector sees it, reflecting the properties the scripts set. */
  attribute(name) {
    if (name === 'tabindex') return this.tabIndex === undefined ? undefined : String(this.tabIndex);
    if (name === 'open' || name === 'hidden') return this[name] ? '' : undefined;
    if (name.startsWith('data-')) return this.dataset[name.slice(5).replace(/-([a-z])/g, (_, letter) => letter.toUpperCase())];
    return this.attributes[name];
  }

  /** Whether this element matches one compound selector such as `.tok[data-type]` or `details:not([open])`. */
  compound(selector) {
    const pattern = /^([a-z]+)|\.([\w-]+)|\[([\w-]+)(?:="([^"]*)")?\]|:not\(([^)]*)\)|:disabled/gy;
    let match;
    let at = 0;
    while (at < selector.length && (pattern.lastIndex = at, match = pattern.exec(selector))) {
      at = pattern.lastIndex;
      const [whole, tag, name, attribute, value, negated] = match;
      if (tag && this.tagName !== tag.toUpperCase()) return false;
      if (name && !this.classList.contains(name)) return false;
      if (attribute) {
        const actual = this.attribute(attribute);
        if (actual === undefined || (value !== undefined && actual !== value)) return false;
      }
      if (negated !== undefined && this.compound(negated)) return false;
      if (whole === ':disabled' && !this.disabled) return false;
    }
    if (at !== selector.length) throw new Error(`unsupported selector: ${selector}`);
    return true;
  }
  matches(selector) { return alternatives(selector).some(part => this.compound(part)); }
  closest(selector) {
    for (let at = this; at instanceof Element && at !== this.ownerDocument; at = at.parentNode) if (at.matches(selector)) return at;
    return null;
  }
  querySelectorAll(selector) {
    const found = [];
    const visit = node => {
      for (const child of node.children) {
        if (!(child instanceof Element)) continue;
        if (child.matches(selector)) found.push(child);
        visit(child);
      }
    };
    visit(this);
    return found;
  }
  querySelector(selector) { return this.querySelectorAll(selector)[0] ?? null; }

  addEventListener(type, handler) { (this.listeners[type] ??= []).push(handler); }
  /** Call this element's own listeners, without bubbling. */
  emit(type, event) { for (const handler of this.listeners[type] || []) handler(event); }
  /** Dispatch a bubbling event from this element up to the document, honouring both ways of stopping it. */
  dispatch(type, fields = {}) {
    const event = { type, target: this, defaultPrevented: false, stopped: false, halted: false,
      preventDefault() { this.defaultPrevented = true; }, stopPropagation() { this.stopped = true; },
      stopImmediatePropagation() { this.stopped = true; this.halted = true; }, ...fields };
    for (let at = this; at && !event.stopped; at = at.parentNode) {
      for (const handler of [...(at.listeners[type] || [])]) { if (event.halted) break; handler(event); }
    }
    return event;
  }

  get focusable() {
    if (this.disabled || (this.tabIndex === undefined && !natives.has(this.tagName))) return false;
    for (let at = this; at instanceof Element; at = at.parentNode) if (at.hidden) return false;
    return true;
  }
  focus() {
    const document = this.ownerDocument;
    if (!this.focusable || document.activeElement === this) return;
    const previous = document.activeElement;
    document.activeElement = this;
    previous?.dispatch('focusout');
    this.dispatch('focusin');
  }
  blur() {
    const document = this.ownerDocument;
    if (document.activeElement !== this) return;
    document.activeElement = document.body;
    this.dispatch('focusout');
  }
  click() { if (!this.disabled) this.dispatch('click'); }
  select() {}
  scrollIntoView() {}
  getBoundingClientRect() { return { left: 0, top: 0, right: 0, bottom: 0, width: 0, height: 0 }; }
}

const Node = { ELEMENT_NODE: 1, TEXT_NODE: 3 };
const voids = new Set(['IMG', 'BR', 'HR']);

/**
 * Well-formed HTML such as a Markdown renderer gives, parsed into source
 * nodes: enough for a page to read, not elements it can show.
 */
class DOMParser {
  parseFromString(html) {
    const decode = text => text.replace(/&(amp|lt|gt|quot|#39);/g, (_, name) => ({ amp: '&', lt: '<', gt: '>', quot: '"', '#39': '\'' })[name]);
    const node = (tagName, attributes) => ({ nodeType: Node.ELEMENT_NODE, tagName, childNodes: [],
      getAttribute: name => attributes[name] ?? null,
      get textContent() { return this.childNodes.map(child => child.textContent).join(''); } });
    const body = node('BODY', {});
    const open = [body];
    for (const [, close, tag, attributes, text] of html.matchAll(/<(\/?)([a-zA-Z0-9]+)([^>]*)>|([^<]+)/g)) {
      if (text !== undefined) { open.at(-1).childNodes.push({ nodeType: Node.TEXT_NODE, textContent: decode(text) }); continue; }
      if (close) { open.pop(); continue; }
      const element = node(tag.toUpperCase(), Object.fromEntries([...attributes.matchAll(/([a-z-]+)="([^"]*)"/g)]
        .map(([, name, value]) => [name, decode(value)])));
      open.at(-1).childNodes.push(element);
      if (!voids.has(element.tagName)) open.push(element);
    }
    return { body };
  }
}

/**
 * A page with an element for each of [ids] in its body and the protocol's
 * schema, running [scripts] from media/ in order, as the view's HTML does
 * after the shared scripts.
 */
function page({ ids, scripts, platform = 'Mac', saved }) {
  const document = new Element(null, 'document');
  document.ownerDocument = document;
  const element = tag => new Element(document, tag);
  document.documentElement = element('html');
  document.documentElement.parentNode = document;
  document.body = element('body');
  document.documentElement.append(document.body);
  document.activeElement = document.body;
  const nodes = new Map(ids.map(id => [id, element(id === 'query' || id === 'pattern' || id === 'compatible' ? 'input' : 'div')]));
  for (const [id, node] of nodes) { node.id = id; document.body.append(node); }
  // The protocol's schema, which the view writes into every page for protocol.js.
  const protocol = element('script');
  protocol.id = 'graded-protocol';
  protocol.textContent = fs.readFileSync(path.resolve(__dirname, '../media/protocol.json'), 'utf8');
  document.body.append(protocol);
  document.getElementById = id => id === protocol.id ? protocol : nodes.get(id) ?? null;
  document.createElement = element;
  document.createDocumentFragment = () => element('fragment');
  const window = element('window');
  let selection = { isCollapsed: true };
  window.getSelection = () => selection;
  const messages = [];
  const context = vm.createContext({ document, window, navigator: { userAgent: platform },
    acquireVsCodeApi: () => ({ postMessage: message => messages.push(message), getState: () => saved, setState: next => { saved = next; } }),
    setTimeout, clearTimeout, Node, DOMParser });
  for (const name of [...sharedScripts, ...scripts]) {
    const filename = path.resolve(__dirname, '../media', name);
    vm.runInContext(fs.readFileSync(filename, 'utf8'), context, { filename });
  }
  /** Every text shown in a node, in document order: element text and the strings terms append. */
  const text = node => typeof node === 'string' ? node : node.hidden ? ''
    : [node.textContent, ...node.children.map(text)].filter(Boolean).join(' ');
  return { nodes, messages, document, window, context, text,
    /** What the page asked VS Code to keep for when it is next created. */
    saved: () => saved,
    post: data => window.emit('message', { data }),
    select: anchorNode => { selection = { isCollapsed: false, anchorNode }; },
    collapse: () => { selection = { isCollapsed: true }; document.emit('selectionchange', {}); },
    press: (node, key, modifiers = {}) => node.dispatch('keydown', { key, ...modifiers })
  };
}

module.exports = { page };
