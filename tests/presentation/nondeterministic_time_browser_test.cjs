'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-nondeterministic-time-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/libraries/complexity/assets/diagrams/computation'), path.join(output, 'assets/diagrams/computation'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/computation/branch-allowance.svg'), 'utf8').replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>Branch allowance regression</title><link rel="stylesheet" href="assets/site.css"></head><body><main>
<figure class="diagram"><div id="branches" class="interactive-figure" data-script="assets/diagrams/computation/branch-allowance.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Actual acceptance and a separate all-branch allowance.</figcaption></figure>
</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml' };
const server = http.createServer((request, response) => {
  const file = path.join(output, decodeURIComponent(request.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream'); response.end(fs.readFileSync(file));
});
const range = (locator, value) => locator.evaluate((input, n) => {
  input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
// Independent oracle: breadth-first enumeration of the actual finite instruction choices.
const successors = looping => state => ({ q: ['a', 'u'], a: [], u: ['v'], v: ['r'], r: looping ? ['r'] : [] })[state];
const exceeds = (next, bound) => {
  let frontier = ['q'];
  for (let depth = 0; depth <= bound; depth++) frontier = frontier.flatMap(next);
  return frontier.length > 0;
};
const accepts = next => {
  const pending = ['q'], visited = new Set();
  while (pending.length) {
    const state = pending.shift(); if (visited.has(state)) continue; visited.add(state);
    const children = next(state); if (state === 'a' && children.length === 0) return true;
    pending.push(...children);
  }
  return false;
};
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 900 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`); await page.waitForSelector('#branches.figure-ready');
      const figure = page.locator('#branches'), status = figure.locator('.figure-readout[role="status"]');
      assert.equal(await status.getAttribute('aria-live'), 'polite'); assert.equal(await status.getAttribute('aria-atomic'), 'true');
      assert.ok(await figure.evaluate(element => {
        const svg = element.querySelector('.figure-stage svg'), controls = element.querySelector('.figure-controls'), status = element.querySelector('.figure-readout');
        return svg.nextElementSibling === controls && controls.contains(element.querySelector('button'))
          && Boolean(controls.compareDocumentPosition(status) & Node.DOCUMENT_POSITION_FOLLOWING);
      }), 'the graph, controls and mathematical status remain adjacent');
      const toggle = figure.locator('button[aria-pressed]');
      for (const looping of [false, true]) {
        if (looping) { await toggle.focus(); await page.keyboard.press('Enter'); }
        assert.equal(await toggle.getAttribute('aria-pressed'), String(looping));
        const next = successors(looping);
        for (let bound = 0; bound <= 6; bound++) {
          await range(figure.getByRole('slider', { name: 'Claimed instruction allowance' }), bound);
          const text = await status.innerText(), failed = exceeds(next, bound);
          assert.equal(accepts(next), true, 'acceptance is independent of the claimed allowance');
          assert.ok(text.includes('Acceptance: yes, via q → a.'));
          assert.ok(text.includes(`Claimed allowance: ${bound} instructions. All-branch condition: ${failed ? 'fails' : 'holds'}.`));
          if (failed) {
            const paragraphs = await figure.locator('p').allTextContents();
            const witness = paragraphs.find(item => item.startsWith('Counterexample prefix:'));
            const match = witness.match(/Counterexample prefix: (.+); length (\d+) > allowance (\d+)\./);
            const states = match[1].split(' → '), length = Number(match[2]);
            assert.equal(states[0], 'q'); assert.equal(states.length - 1, length); assert.ok(length > bound);
            for (let i = 0; i < states.length - 1; i++) assert.ok(next(states[i]).includes(states[i + 1]), 'every witness edge is an actual enabled instruction');
          }
        }
      }
      const announced = await status.innerText();
      await toggle.focus(); await page.keyboard.press('Enter');
      assert.notEqual(await status.innerText(), announced); assert.ok(await toggle.evaluate(button => document.activeElement === button));
      await page.keyboard.press('Enter');
      for (const colorScheme of ['light', 'dark']) {
        await page.emulateMedia({ colorScheme });
        await figure.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${colorScheme}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 900 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      assert.ok(await figure.evaluate(element => {
        const frame = element.getBoundingClientRect(), svg = element.querySelector('.figure-stage svg').getBoundingClientRect();
        return svg.left >= frame.left && svg.right <= frame.right + 1;
      }), 'the complete graph fits inside its mobile frame');
      await figure.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-mobile.png`) });
      await page.emulateMedia({ reducedMotion: 'reduce' });
      const before = await status.innerText(); await page.waitForTimeout(150); assert.equal(await status.innerText(), before);
      await page.emulateMedia({ media: 'print' }); assert.ok(await figure.locator('.figure-preview').isVisible());
      assert.deepEqual(errors, []); await page.close(); console.log(`${base}: branch enumeration, acceptance, actual prefix witnesses, status/keyboard, themes, mobile and print passed`);
    }
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
  console.log(`Review files: ${output}`);
})().catch(error => { server.close(); console.error(error); process.exitCode = 1; });
