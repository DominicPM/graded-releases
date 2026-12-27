'use strict';

// Finite probability and cooperative-game figures.
const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-information-figures-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
// Each figure is read from the root of the library that owns it.
for (const [root, name] of [['src/mathematics', 'information/entropy'], ['src/mathematics', 'information/mutual-information'], ['src/libraries/economics', 'games/core']]) {
  for (const extension of ['js', 'svg']) {
    const file = `assets/diagrams/${name}.${extension}`;
    fs.mkdirSync(path.dirname(path.join(output, file)), { recursive: true });
    fs.copyFileSync(path.join(repo, root, file), path.join(output, file));
  }
}
const figure = (name, id) => {
  const svg = fs.readFileSync(path.join(output, `assets/diagrams/${name}.svg`), 'utf8')
    .replace('<svg ', '<svg class="figure-preview" ')
    .replace(/\bid="([^"]+)"/g, (_, value) => `id="${id}-${value}"`)
    .replace(/aria-labelledby="title desc"/, `aria-labelledby="${id}-title ${id}-desc"`);
  return `<figure class="diagram"><div id="${id}" class="interactive-figure" data-script="assets/diagrams/${name}.js">${svg}<div class="figure-stage" hidden></div></div><figcaption>${name}</figcaption></figure>`;
};
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html data-theme="light"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"></head><body><main>${figure('information/entropy', 'entropy')}${figure('information/mutual-information', 'mutual')}${figure('games/core', 'core')}</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((request, response) => {
  const file = path.join(output, decodeURIComponent(request.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) {
    response.writeHead(404).end(); return;
  }
  response.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  response.end(fs.readFileSync(file));
});
const setRange = async (input, value) => input.evaluate((node, value) => {
  node.value = String(value); node.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1050, height: 950 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`);
      const entropy = page.locator('#entropy'), mutual = page.locator('#mutual'), core = page.locator('#core');
      await entropy.scrollIntoViewIfNeeded(); await page.waitForSelector('#entropy.figure-ready');
      const weights = entropy.locator('.figure-parameters input');
      const readouts = entropy.locator('.figure-readout');
      // Known analytical values: H(.8,.2), cross-entropy against (.2,.8), KL.
      assert.match(await readouts.nth(0).textContent(), /0\.5004.*1\.3322.*0\.8318/);
      for (const [p, q, supported] of [[1, 0, false], [0, 1, false], [0, 0, true], [1, 1, true], [.5, .5, true]]) {
        await setRange(weights.nth(0), p); await setRange(weights.nth(1), q);
        if (!supported) {
          assert.match(await readouts.nth(0).textContent(), /No finite/);
          assert.match(await readouts.nth(1).textContent(), /Support condition fails.*\+∞/);
        } else {
          assert.match(await readouts.nth(0).textContent(), p === .5 ? /0\.6931.*0\.6931.*0\.0000/ : /0\.0000.*0\.0000.*0\.0000/);
          assert.match(await readouts.nth(1).textContent(), /distributions agree/);
        }
      }
      // Cross-entropy distinguishes direction: D(p||q) is generally asymmetric.
      await setRange(weights.nth(0), .8); await setRange(weights.nth(1), .5);
      assert.match(await readouts.nth(0).textContent(), /0\.1927/);
      await setRange(weights.nth(0), .5); await setRange(weights.nth(1), .8);
      assert.match(await readouts.nth(0).textContent(), /0\.2231/);
      await entropy.locator('.figure-reset').click();
      await entropy.locator('.figure-play').click();
      await page.waitForFunction(input => Number(input.value) > .21, await weights.nth(1).elementHandle()); await entropy.locator('.figure-play').click();
      assert.ok(Number(await weights.nth(1).inputValue()) > .21);
      await mutual.scrollIntoViewIfNeeded(); await page.waitForSelector('#mutual.figure-ready');
      const dependence = mutual.locator('.figure-parameters input');
      for (const r of [-1, -.6, 0, .6, 1]) {
        await setRange(dependence, r);
        const masses = await mutual.locator('[data-joint-probability]').evaluateAll(nodes => nodes.map(node => Number(node.getAttribute('data-joint-probability'))));
        assert.equal(masses.length, 4);
        for (const pair of [[0, 1], [2, 3], [0, 2], [1, 3]]) assert.ok(Math.abs(masses[pair[0]] + masses[pair[1]] - .5) < 1e-12);
        // Recover the entropy from the displayed joint law, independently of the factory's binary formula.
        const jointEntropy = -masses.reduce((sum, p) => sum + (p ? p * Math.log(p) : 0), 0);
        const expectedInformation = 2 * Math.LN2 - jointEntropy;
        const shown = await mutual.locator('.figure-readout').textContent();
        assert.ok(Math.abs(Number(shown.match(/H\(X,Y\) = (\d+\.\d+)/)[1]) - jointEntropy) < .000051);
        assert.ok(Math.abs(Number(shown.match(/I\(X;Y\) = (\d+\.\d+)/)[1]) - expectedInformation) < .000051, JSON.stringify({ r, masses, expectedInformation, shown }));
      }
      await mutual.getByRole('button', { name: 'Independence', exact: true }).click();
      assert.match(await mutual.locator('[aria-live]').textContent(), /Independent/);
      assert.match(await mutual.locator('.figure-readout').textContent(), /I\(X;Y\) = 0\.0000/);
      for (const name of ['Certain agreement', 'Certain opposition']) {
        await mutual.getByRole('button', { name, exact: true }).click();
        assert.match(await mutual.locator('[aria-live]').textContent(), /Conditional uncertainty is zero/);
        assert.match(await mutual.locator('.figure-readout').textContent(), /I\(X;Y\) = 0\.6931/);
      }
      await mutual.locator('.figure-reset').click(); await mutual.locator('.figure-play').click();
      await page.waitForFunction(input => Number(input.value) < .59, await dependence.elementHandle()); await mutual.locator('.figure-play').click();
      assert.ok(Number(await dependence.inputValue()) < .59);
      await setRange(mutual.locator('[aria-label="Animation progress"]'), 1);
      assert.match(await mutual.locator('[aria-live]').textContent(), /Independent/);
      await core.scrollIntoViewIfNeeded(); await page.waitForSelector('#core.figure-ready');
      const worth = core.locator('.figure-parameters input');
      // Invert the affine plot independently, then check all defining claims.
      const vertices = () => core.locator('.figure-stage polygon').nth(1).evaluate(node => Array.from(node.points, point => {
        const c = (290 - point.y) / 240, b = (point.x - 60 - 180 * c) / 360;
        return [1 - b - c, b, c];
      }));
      for (const t of [0, .1, .5, .6, .666, .667, .8, 1]) {
        await setRange(worth, t); const allocations = await vertices();
        if (t > 2 / 3) {
          assert.equal(allocations.length, 0); assert.match(await core.locator('.figure-readout').textContent(), /which fails/);
        } else {
          assert.ok(allocations.length >= 3);
          for (const allocation of allocations) {
            for (const value of allocation) assert.ok(value >= -1e-6 && value <= 1 - t + 1e-6);
            assert.ok(Math.abs(allocation.reduce((a, b) => a + b) - 1) < 1e-9);
          }
        }
      }
      await core.getByRole('button', { name: 'Set t = 2/3', exact: true }).click();
      for (const allocation of await vertices()) for (const value of allocation) assert.ok(Math.abs(value - 1 / 3) < 1e-6);
      assert.match(await core.locator('.figure-readout').textContent(), /remaining margin = 0\.0000/);
      await core.locator('.figure-reset').click(); await core.locator('.figure-play').click();
      await page.waitForFunction(input => Number(input.value) > .51, await worth.elementHandle()); await core.locator('.figure-play').click();
      assert.ok(Number(await worth.inputValue()) > .51);
      for (const theme of ['light', 'dark']) {
        await page.evaluate(value => document.documentElement.dataset.theme = value, theme);
        for (const host of [entropy, mutual, core]) {
          await host.scrollIntoViewIfNeeded();
          assert.notEqual(await host.locator('.figure-stage svg').evaluate(node => getComputedStyle(node).color), '');
          assert.ok(await host.locator('.figure-play').evaluate(node => parseFloat(getComputedStyle(node).borderRadius) > 0));
        }
      }
      await mutual.scrollIntoViewIfNeeded(); await mutual.screenshot({ path: path.join(output, 'mutual-wide.png') });
      await page.setViewportSize({ width: 390, height: 844 }); await entropy.scrollIntoViewIfNeeded();
      await page.waitForFunction(() => document.querySelector('#entropy .figure-stage svg').getAttribute('viewBox') === '0 0 360 690');
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      await mutual.scrollIntoViewIfNeeded();
      await page.waitForFunction(() => document.querySelector('#mutual .figure-stage svg').getAttribute('viewBox') === '0 0 380 710');
      await mutual.screenshot({ path: path.join(output, 'mutual-narrow.png') });
      await page.emulateMedia({ media: 'print' });
      assert.ok(await entropy.locator('.figure-preview').isVisible()); assert.ok(await mutual.locator('.figure-preview').isVisible()); assert.ok(await core.locator('.figure-preview').isVisible());
      assert.deepEqual(errors, []);
      await page.close(); console.log(`Passed numerical, support, controls, themes, mobile and print: ${base}`);
    }
    const reduced = await browser.newPage({ reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#entropy.figure-ready');
    assert.match(await reduced.locator('#entropy .figure-play').textContent(), /Step/);
    await reduced.locator('#mutual').scrollIntoViewIfNeeded(); await reduced.waitForSelector('#mutual.figure-ready');
    await reduced.locator('#mutual .figure-play').click();
    assert.ok(Number(await reduced.locator('#mutual .figure-parameters input').inputValue()) < .6);
    await reduced.close();
    const staticPage = await browser.newPage({ javaScriptEnabled: false });
    await staticPage.goto(`file://${output}/index.html`);
    assert.ok(await staticPage.locator('#entropy .figure-preview').isVisible());
    assert.ok(await staticPage.locator('#mutual .figure-preview').isVisible());
    assert.ok(await staticPage.locator('#core .figure-preview').isVisible()); await staticPage.close();
    console.log(`Screenshots: ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { server.close(); console.error(error); process.exitCode = 1; });
