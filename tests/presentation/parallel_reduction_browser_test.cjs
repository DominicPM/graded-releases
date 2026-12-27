'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-parallel-reduction-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/libraries/programming-languages/assets/diagrams/computation'), path.join(output, 'assets/diagrams/computation'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/computation/parallel-reduction.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Parallel reduction regression</title></head><body><main>
<figure class="diagram"><div id="reduction" class="interactive-figure" data-script="assets/diagrams/computation/parallel-reduction.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Two ordinary joining steps versus one parallel joining step.</figcaption></figure>
</main><script src="assets/figures.js"></script></body></html>`);
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  const mime = { '.js': 'text/javascript', '.css': 'text/css', '.html': 'text/html', '.svg': 'image/svg+xml' };
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream'); res.end(fs.readFileSync(file));
});
const range = (input, value) => input.evaluate((element, position) => {
  element.value = String(position); element.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      for (const theme of ['light', 'dark']) for (const width of [1100, 390]) {
        const page = await browser.newPage({ viewport: { width, height: 1000 } });
        const errors = [], external = [];
        page.on('pageerror', error => errors.push(error.message));
        page.on('request', request => { if (!/^(file:|data:|http:\/\/127\.0\.0\.1:)/.test(request.url())) external.push(request.url()); });
        await page.goto(`${base}/index.html`);
        await page.evaluate(value => { document.documentElement.dataset.theme = value; }, theme);
        await page.waitForSelector('#reduction.figure-ready');
        const host = page.locator('#reduction'), stage = host.locator('[data-reduction-stage]');
        const status = host.getByRole('status'), next = host.getByRole('button', { name: 'Next reduction stage' });
        const reset = host.getByRole('button', { name: 'Reset animation' }), progress = host.getByRole('slider', { name: 'Animation progress' });
        assert.equal(await stage.getAttribute('data-reduction-stage'), '0');
        await next.click(); assert.equal(await stage.getAttribute('data-reduction-stage'), '1');
        assert.ok((await host.textContent()).includes('T →β AA'));
        await next.click(); assert.equal(await stage.getAttribute('data-reduction-stage'), '2');
        assert.match(await status.textContent(), /Current left term: zA/);
        assert.ok((await host.textContent()).includes('AA ⇒ zz ⇐ (λx.xx)z'));
        await host.locator('select').selectOption('right');
        assert.match(await status.textContent(), /Current left term: Az/);
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        // The mathematical scene, controls and result precede longer explanations.
        assert.equal(await host.evaluate(element => {
          const root = element.querySelector('.figure-stage');
          return root.children[0].hasAttribute('data-reduction-stage') && root.children[1].classList.contains('figure-controls') && root.children[2].getAttribute('role') === 'status';
        }), true);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        await next.click(); assert.equal(await stage.getAttribute('data-reduction-stage'), '3');
        assert.ok((await host.textContent()).includes('AA →β Az →β zz'));
        await reset.click(); assert.equal(await stage.getAttribute('data-reduction-stage'), '0');
        await range(progress, 2 / 3); assert.equal(await stage.getAttribute('data-reduction-stage'), '2');
        await progress.focus(); await page.keyboard.press('Home'); assert.equal(await stage.getAttribute('data-reduction-stage'), '0');
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => document.querySelector('[data-reduction-stage]').dataset.reductionStage === '1');
          await host.getByRole('button', { name: 'Pause animation' }).click();
          assert.equal(await stage.getAttribute('data-reduction-stage'), '1');
        }
        assert.deepEqual(errors, []); assert.deepEqual(external, []);
        await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1000 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#reduction.figure-ready');
    const step = reduced.getByRole('button', { name: 'Advance animation one step' });
    await step.focus();
    for (const expected of ['1', '2', '3']) {
      await reduced.keyboard.press('Enter');
      assert.equal(await reduced.locator('[data-reduction-stage]').getAttribute('data-reduction-stage'), expected);
    }
    await reduced.waitForTimeout(100);
    assert.equal(await reduced.locator('[data-reduction-stage]').getAttribute('data-reduction-stage'), '3');
    // Printing after mounting still selects the static companion.
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true);
    assert.equal(await reduced.locator('.figure-stage').isVisible(), false);
    await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1000 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`);
    assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    assert.match(await noScript.locator('.figure-preview desc').textContent(), /Ordinary reduction from AA requires two steps/);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') });
    await noScript.close();
    console.log(`parallel reduction: stages, both orders, playback, seek/reset, keyboard, reduced motion, themes, narrow layout, offline loading and fallback passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
