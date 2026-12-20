'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..'), output = temporaryDirectory('graded-prefix-code-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.mkdirSync(path.join(output, 'assets/diagrams/information'), { recursive: true });
for (const extension of ['js', 'svg']) fs.copyFileSync(path.join(repo, `src/mathematics/assets/diagrams/information/prefix-decoding.${extension}`), path.join(output, `assets/diagrams/information/prefix-decoding.${extension}`));
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/information/prefix-decoding.svg'), 'utf8');
const figure = id => `<figure class="diagram"><div id="${id}" class="interactive-figure" data-script="assets/diagrams/information/prefix-decoding.js">${preview.replace('<svg ', '<svg class="figure-preview" ').replace(/\bid="([^"]+)"/g, (_, name) => `id="${id}-${name}"`).replace('aria-labelledby="title desc"', `aria-labelledby="${id}-title ${id}-desc"`)}<div class="figure-stage" hidden></div></div><figcaption>Read a binary prefix code</figcaption></figure>`;
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html data-theme="light"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"></head><body><main>${figure('first')}${figure('second')}</main><script src="assets/figures.js"></script></body></html>`);
const server = http.createServer((request, response) => {
  const file = path.join(output, decodeURIComponent(request.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', ({ '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' })[path.extname(file)] || 'application/octet-stream');
  response.end(fs.readFileSync(file));
});
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1000, height: 950 } }), errors = [];
      page.on('pageerror', error => errors.push(error.message)); await page.goto(`${base}/index.html`);
      const first = page.locator('#first'), second = page.locator('#second');
      for (const host of [first, second]) { await host.scrollIntoViewIfNeeded(); await host.locator('.figure-stage').waitFor({ state: 'visible' }); }
      await first.scrollIntoViewIfNeeded();
      const readout = first.locator('.figure-readout').nth(1), next = first.getByRole('button', { name: 'Read next bit', exact: true });
      assert.equal(await readout.getAttribute('role'), 'status');
      assert.equal(await readout.getAttribute('aria-live'), 'polite');
      assert.equal(await readout.getAttribute('aria-atomic'), 'true');
      assert.ok(await first.locator('.figure-stage').evaluate(stage => {
        const [plot, controls, stream, result, ...instructions] = stage.children;
        return plot.tagName.toLowerCase() === 'svg' && controls.classList.contains('figure-controls')
          && stream.classList.contains('figure-readout') && result.getAttribute('role') === 'status'
          && instructions.length > 0 && instructions.every(node => node.matches('p.figure-explanation:not(.figure-readout)'));
      }), 'picture, controls and results precede longer instructions');
      assert.match(await readout.textContent(), /Decoded symbols: none\. Pending prefix: empty/);
      await page.waitForTimeout(100); assert.equal(await first.locator('input').inputValue(), '0');
      // Analytical trace of 0 | 10 | 11 | 0, including unfinished internal nodes.
      for (const [decoded, pending] of [['A', 'empty'], ['A', '1'], ['A B', 'empty'], ['A B', '1'], ['A B C', 'empty'], ['A B C A', 'empty']]) {
        await next.click(); assert.ok((await readout.textContent()).includes(`Decoded symbols: ${decoded}. Pending prefix: ${pending}.`));
      }
      assert.match(await readout.textContent(), /decoding is complete/); assert.ok(await next.isDisabled());
      assert.equal(await second.locator('input').inputValue(), '0');
      await first.getByRole('button', { name: 'Restart', exact: true }).click();
      await next.focus(); await page.keyboard.press('Space'); assert.equal(await first.locator('input').inputValue(), '1');
      await first.locator('input').focus(); await page.keyboard.press('ArrowRight'); assert.equal(await first.locator('input').inputValue(), '2');
      await first.getByRole('button', { name: 'Incomplete: 01', exact: true }).click();
      assert.equal(await first.locator('input').inputValue(), '0'); await next.click(); await next.click();
      assert.match(await readout.textContent(), /Decoded symbols: A\. Pending prefix: 1\..*ends inside a codeword/);
      assert.ok(await next.isDisabled());
      await first.getByRole('button', { name: 'Single C: 11', exact: true }).click(); await next.click(); await next.click();
      assert.match(await readout.textContent(), /Decoded symbols: C\. Pending prefix: empty/);
      for (const theme of ['light', 'dark']) {
        await page.evaluate(value => document.documentElement.dataset.theme = value, theme);
        assert.ok(await next.evaluate(node => parseFloat(getComputedStyle(node).borderRadius) > 0));
        assert.ok(await first.locator('svg:not(.figure-preview) rect').evaluateAll(nodes => nodes.every(node => node.getBBox().x >= 0 && node.getBBox().x + node.getBBox().width <= 440)));
      }
      await page.setViewportSize({ width: 390, height: 844 }); assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      await page.emulateMedia({ media: 'print' }); assert.ok(await first.locator('.figure-preview').isVisible());
      await page.evaluate(() => document.querySelector('#first').remove()); assert.deepEqual(errors, []);
      await page.close(); console.log(`Passed prefix decoding, incomplete input, keyboard, independent figures, themes and print: ${base}`);
    }
    const reduced = await browser.newPage({ reducedMotion: 'reduce' }); await reduced.goto(`file://${output}/index.html`);
    await reduced.waitForSelector('#first.figure-ready'); assert.ok(await reduced.locator('#first').getByRole('button', { name: 'Read next bit', exact: true }).isVisible()); await reduced.close();
    const staticPage = await browser.newPage({ javaScriptEnabled: false }); await staticPage.goto(`file://${output}/index.html`);
    assert.ok(await staticPage.locator('#first .figure-preview').isVisible()); await staticPage.close();
  } finally { await browser.close(); server.close(); }
})().catch(error => { server.close(); console.error(error); process.exitCode = 1; });
