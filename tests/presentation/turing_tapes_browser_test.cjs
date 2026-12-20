'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-turing-tapes-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/computation'), path.join(output, 'assets/diagrams/computation'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/computation/tape-contents.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>Tape contents regression</title><link rel="stylesheet" href="assets/site.css"></head><body><main>
<figure class="diagram"><div id="tapes" class="interactive-figure" data-script="assets/diagrams/computation/tape-contents.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Different stored windows, equal represented contents.</figcaption></figure>
</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml' };
const server = http.createServer((request, response) => {
  const file = path.join(output, decodeURIComponent(request.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  response.end(fs.readFileSync(file));
});
const range = (locator, value) => locator.evaluate((input, n) => {
  input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 900 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`); await page.waitForSelector('#tapes.figure-ready');
      const figure = page.locator('#tapes');
      const status = figure.locator('.figure-readout[role="status"]');
      assert.equal(await status.getAttribute('aria-live'), 'polite'); assert.equal(await status.getAttribute('aria-atomic'), 'true');
      assert.ok(await figure.evaluate(element => {
        const svg = element.querySelector('.figure-stage svg'), controls = element.querySelector('.figure-controls'), status = element.querySelector('.figure-readout');
        return svg.nextElementSibling === controls && controls.contains(element.querySelector('button'))
          && Boolean(controls.compareDocumentPosition(status) & Node.DOCUMENT_POSITION_FOLLOWING);
      }), 'picture, movement/padding controls and status remain adjacent in reading order');
      // Independent oracle: absolute integer positions in a sparse tape, not two-list movements.
      let head = 0, movements = 0, contents = new Map([[0, 1], [2, 1]]);
      const check = async () => {
        const paragraphs = await figure.locator('p').allTextContents();
        const tapes = paragraphs.filter(text => /^[AB]: left =/.test(text)).map(text => {
          const match = text.match(/left = (\[.*?\]); read = (\d+); right = (\[.*?\])\./);
          return { left: JSON.parse(match[1]), read: Number(match[2]), right: JSON.parse(match[3]) };
        });
        assert.equal(tapes.length, 2);
        const extent = Math.max(...tapes.flatMap(tape => [tape.left.length, tape.right.length]),
          ...[...contents.keys()].map(position => Math.abs(position - head))) + 1;
        for (const tape of tapes) {
          for (let offset = -extent; offset <= extent; offset++) {
            const actual = offset === 0 ? tape.read : (offset < 0 ? tape.left[-offset - 1] : tape.right[offset - 1]) ?? 0;
            assert.equal(actual, contents.get(head + offset) || 0, `absolute tape observation at ${head + offset}`);
          }
        }
        // Outside this union of supports, both descriptors and the independent oracle are blank.
        const readout = await figure.locator('.figure-readout').innerText();
        assert.ok(readout.includes(`Head displacement ${head}; movements ${movements};`));
        assert.ok(readout.includes('contents agree at every position'));
        assert.ok(readout.includes(JSON.stringify(tapes[0]) === JSON.stringify(tapes[1]) ? 'descriptors are identical' : 'descriptors differ'));
        return tapes;
      };
      const padding = figure.getByRole('slider', { name: 'Initial blank padding on each side of B' });
      for (let n = 0; n <= 4; n++) {
        await range(padding, n); const tapes = await check();
        assert.equal(tapes[1].left.length, n); assert.equal(tapes[1].right.length, n + 2);
      }
      await range(padding, 2);
      const before = await status.innerText();
      const keyboardMove = figure.getByRole('button', { name: 'Move both right', exact: true });
      await keyboardMove.focus(); await page.keyboard.press('Enter'); head++; movements++; await check();
      assert.notEqual(await status.innerText(), before);
      assert.ok(await keyboardMove.evaluate(button => document.activeElement === button), 'status updates preserve keyboard focus');
      for (const action of ['R', 'R', 'R', '1', 'L', 'L', 'L', 'L', 'L', '1', ...Array(12).fill('R'), ...Array(15).fill('L'), '0']) {
        await figure.getByRole('button', { name: action === 'L' ? 'Move both left' : action === 'R' ? 'Move both right' : `Write ${action} in both`, exact: true }).click();
        if (action === 'L' || action === 'R') { head += action === 'L' ? -1 : 1; movements++; }
        else contents.set(head, Number(action));
        await check();
      }
      await figure.getByRole('button', { name: 'Reset to blank tape', exact: true }).click();
      head = 0; movements = 0; contents = new Map();
      await figure.getByRole('button', { name: 'Move both right', exact: true }).click(); head++; movements++;
      await figure.getByRole('button', { name: 'Move both left', exact: true }).click(); head--; movements++;
      const roundTrip = await check();
      assert.deepEqual(roundTrip[0], { left: [], read: 0, right: [0] }, 'round-trip movement can retain extra stored blank padding');
      await range(padding, 0); movements = 0;
      const empty = await check(); assert.deepEqual(empty[0], empty[1]);
      assert.ok(!(await figure.locator('.figure-readout').innerText()).includes('±1…±0'));
      const reset = figure.getByRole('button', { name: 'Reset to 101', exact: true });
      await reset.focus(); await page.keyboard.press('Enter'); contents = new Map([[0, 1], [2, 1]]);
      await range(padding, 2); await check();
      for (const colorScheme of ['light', 'dark']) {
        await page.emulateMedia({ colorScheme });
        await figure.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${colorScheme}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 900 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      assert.ok(await figure.evaluate(element => {
        const frame = element.getBoundingClientRect(), svg = element.querySelector('.figure-stage svg').getBoundingClientRect();
        return svg.left >= frame.left && svg.right <= frame.right + 1;
      }), 'the complete SVG fits inside its mobile frame');
      await figure.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-mobile.png`) });
      await page.emulateMedia({ reducedMotion: 'reduce' });
      const paused = await figure.locator('.figure-readout').innerText(); await page.waitForTimeout(150);
      assert.equal(await figure.locator('.figure-readout').innerText(), paused, 'the interaction never autoplays');
      await page.emulateMedia({ media: 'print' });
      assert.ok(await figure.locator('.figure-preview').isVisible()); assert.deepEqual(errors, []);
      await page.close(); console.log(`${base}: absolute-tape invariants, boundaries, keyboard, themes, mobile, reduced motion and print passed`);
    }
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
  console.log(`Review files: ${output}`);
})().catch(error => { server.close(); console.error(error); process.exitCode = 1; });
