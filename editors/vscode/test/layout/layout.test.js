'use strict';
// The views' pages laid out by a real browser, for what the small document
// in webview.js cannot model: where a tooltip goes, and which key is below
// another. Each page is the HTML its view writes, with its own scripts and
// styles, in Playwright's Chromium.
const { test, before, after } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
const { chromium } = require('playwright');
const { GoalsView } = require('../../views/goals');
const { SymbolsView } = require('../../views/symbols');

const root = path.resolve(__dirname, '../..');
let browser;
let directory;

before(async () => {
  if (!fs.existsSync(chromium.executablePath())) {
    throw new Error('Playwright\'s Chromium is missing: run node_modules/.bin/playwright install chromium');
  }
  browser = await chromium.launch({ headless: true });
  directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-layout-'));
});

after(async () => {
  await browser?.close();
  if (directory) fs.rmSync(directory, { recursive: true, force: true });
});

/** The minimal VS Code a view needs to write its page, with media/ served from disk. */
const vscode = {
  Uri: { joinPath: (base, ...parts) => path.join(base, ...parts) },
  commands: { executeCommand: async () => {} }
};

/**
 * Open [view]'s page at [size], as VS Code would show it, and return the
 * Playwright [page], whose messages to the view collect in window.sent, and
 * what the view [posted] to it before it loaded.
 */
async function open(view, size) {
  let html;
  const posted = [];
  view.resolveWebviewView({ visible: true, show() {}, onDidDispose() {}, onDidChangeVisibility() {},
    webview: { cspSource: 'file:', asWebviewUri: file => pathToFileURL(file).href, onDidReceiveMessage() {},
      postMessage: message => posted.push(message), set html(value) { html = value; }, get html() { return html; } } });
  const file = path.join(directory, `${view.id}.html`);
  fs.writeFileSync(file, html);
  const page = await browser.newPage({ viewport: size });
  await page.addInitScript(() => {
    window.sent = [];
    window.acquireVsCodeApi = () => ({ postMessage: message => window.sent.push(message), getState: () => undefined, setState() {} });
  });
  await page.goto(pathToFileURL(file).href);
  return { page, posted };
}

/** Deliver [message] to the page as its view would. */
const deliver = (page, message) => page.evaluate(data => window.postMessage(data, '*'), message);

/** A name of kind fact, [name], alone as a goal's conclusion. */
const factGoal = name => ({ uri: 'file:///Example.grd', version: 1, generation: 1, state: 'checked',
  position: { line: 1, character: 0 }, goals: [{ grade: 'I',
    conclusion: { text: name, spans: [{ start: 0, end: name.length, token: 'function', entity: { kind: 'fact', name } }] } }] });

/** The tooltip's box and the window's size. */
const tooltipBox = page => page.evaluate(() => {
  const box = document.getElementById('tooltip').getBoundingClientRect();
  return { top: box.top, bottom: box.bottom, left: box.left, right: box.right, width: innerWidth, height: innerHeight,
    hidden: document.getElementById('tooltip').hidden };
});

test('a tooltip below a name stays inside the view, however long its documentation', async () => {
  const view = new GoalsView(vscode, root, () => {}, error => { throw error; });
  view.id = 'graded.goals';
  view.update(factGoal('add_comm'));
  const { page } = await open(view, { width: 360, height: 220 });
  await deliver(page, { type: 'state', ...view.state() });
  const name = page.locator('.entity', { hasText: 'add_comm' }).first();
  await name.hover();
  const below = await tooltipBox(page);
  const named = await name.boundingBox();
  assert.equal(below.hidden, false);
  assert.ok(below.top >= named.y + named.height, 'with room beneath the name, the tooltip is below it');
  assert.ok(below.bottom <= below.height && below.right <= below.width, 'and inside the view');
  // Documentation far longer than the view: it is cut to the room there is, and scrolls.
  await page.waitForFunction(() => window.sent.some(message => message.type === 'documentation'));
  const { id } = await page.evaluate(() => window.sent.find(message => message.type === 'documentation'));
  await deliver(page, { type: 'documentation', id, html: { signature: 'add_comm : a + b = b + a', text: 'Commutativity.\n'.repeat(200) } });
  await page.waitForFunction(() => document.querySelector('#tooltip pre'));
  const long = await tooltipBox(page);
  assert.ok(long.top >= 0 && long.bottom <= long.height, `a long tooltip stays inside the view: ${JSON.stringify(long)}`);
  await page.close();
});

test('a tooltip for a name at the foot of the view opens above it', async () => {
  const view = new GoalsView(vscode, root, () => {}, error => { throw error; });
  view.id = 'graded.goals';
  view.update(factGoal('add_comm'));
  const { page } = await open(view, { width: 360, height: 220 });
  await deliver(page, { type: 'state', ...view.state() });
  // Push the name to the foot of the view, leaving the room above it.
  await page.evaluate(() => {
    const name = document.querySelector('.entity');
    Object.assign(name.style, { position: 'fixed', left: `${innerWidth - 40}px`, top: `${innerHeight - 24}px` });
  });
  await page.locator('.entity').first().hover();
  const box = await tooltipBox(page);
  const named = await page.locator('.entity').first().boundingBox();
  assert.ok(box.bottom <= named.y, `the tooltip is above the name: ${JSON.stringify({ box, named })}`);
  assert.ok(box.top >= 0 && box.left >= 0 && box.right <= box.width, `and inside the view: ${JSON.stringify(box)}`);
  await page.close();
});

test('the arrow keys move between the Symbols keys as they are laid out', async () => {
  const memory = { get: (_, fallback) => fallback, update: async () => {} };
  const view = new SymbolsView(vscode, root, memory, async () => {}, async () => {}, async () => {}, error => { throw error; });
  const { page, posted } = await open(view, { width: 420, height: 600 });
  view.ready();
  for (const message of posted) await deliver(page, message);
  const keys = page.locator('#palette .key');
  await keys.first().focus();
  const start = await page.evaluate(() => {
    window.startKey = document.activeElement;
    return document.activeElement.getBoundingClientRect().toJSON();
  });
  await page.keyboard.press('ArrowDown');
  const down = await page.evaluate(() => document.activeElement.getBoundingClientRect().toJSON());
  assert.ok(down.top >= start.bottom, `ArrowDown reaches a key on a lower row: ${JSON.stringify({ start, down })}`);
  assert.ok(Math.abs((down.left + down.right) / 2 - (start.left + start.right) / 2) < start.width,
    'in the same column, as the keys are laid out');
  await page.keyboard.press('ArrowUp');
  // Moving focus may scroll the palette by a fraction of a pixel, so compare the key itself.
  assert.ok(await page.evaluate(() => document.activeElement === window.startKey), 'ArrowUp returns to the key above');
  // Measure the start key again, since moving focus may have scrolled the palette.
  const again = await page.evaluate(() => window.startKey.getBoundingClientRect().toJSON());
  await page.keyboard.press('ArrowRight');
  const right = await page.evaluate(() => document.activeElement.getBoundingClientRect().toJSON());
  assert.ok(right.left >= again.right && Math.abs(right.top - again.top) < 2,
    `ArrowRight reaches the next key in the row: ${JSON.stringify({ start: again, right })}`);
  await page.close();
});
