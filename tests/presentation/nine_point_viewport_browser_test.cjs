'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict'), fs = require('node:fs'), path = require('node:path');
const root = path.resolve(__dirname, '../..'), output = temporaryDirectory('graded-nine-point-viewport-');
fs.cpSync(path.join(root, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.mkdirSync(path.join(output, 'assets/diagrams/geometry'), { recursive: true });
for (const suffix of ['js', 'svg']) fs.copyFileSync(path.join(root, `src/mathematics/assets/diagrams/geometry/nine-point.${suffix}`), path.join(output, `assets/diagrams/geometry/nine-point.${suffix}`));
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><main><figure class="diagram"><div class="interactive-figure" data-script="assets/diagrams/geometry/nine-point.js"><img class="figure-preview" src="assets/diagrams/geometry/nine-point.svg" alt="The nine-point construction"><div class="figure-stage" hidden></div></div><figcaption>The nine-point construction</figcaption></figure></main><script src="assets/site.js"></script><script src="assets/figures.js"></script>`);
const range = (locator, value) => locator.evaluate((input, value) => { input.value = value; input.dispatchEvent(new Event('input', { bubbles: true })); }, value);
(async () => {
  const browser = await launchBrowser();
  try {
    const page = await browser.newPage({ viewport: { width: 1100, height: 1000 } });
    const errors = []; page.on('pageerror', error => errors.push(error.message));
    await page.goto('file://' + output + '/index.html'); await page.waitForSelector('.figure-ready');
    const boardState = () => page.evaluate(() => {
      const board = Object.values(JXG.boards)[0], box = board.getBoundingBox();
      const inside = p => p[0] >= box[0] && p[0] <= box[2] && p[1] <= box[1] && p[1] >= box[3];
      const vertices = ['A', 'B', 'C'].map(name => { const p = board.select(name); return [p.X(), p.Y()]; });
      const centres = ['O', 'H', 'N'].map(name => { const p = board.select(name); return [p.X(), p.Y()]; });
      const circle = Object.values(board.objects).find(o => o.elType === 'circle');
      return { box, verticesInside: vertices.every(inside), centresInside: centres.every(inside),
        circleInside: [[circle.center.X() - circle.Radius(), circle.center.Y() - circle.Radius()],
          [circle.center.X() + circle.Radius(), circle.center.Y() + circle.Radius()]].every(inside) };
    });
    const sliders = page.locator('.figure-slider input');
    const setVertices = async points => { for (let i = 0; i < 6; i++) await range(sliders.nth(i), points[Math.floor(i / 2)][i % 2]); };
    assert.equal((await boardState()).verticesInside, true);
    assert.equal((await boardState()).circleInside, true);
    for (const theme of ['light', 'dark']) {
      await page.evaluate(theme => document.documentElement.dataset.theme = theme, theme);
      await page.screenshot({ path: path.join(output, `default-${theme}.png`) });
    }
    await setVertices([[-1, -1], [6, -1], [-1, 6]]);
    assert.equal((await boardState()).verticesInside, true, 'all slider extrema remain visible');
    assert.equal((await boardState()).centresInside, true);
    assert.equal((await boardState()).circleInside, true);
    for (const theme of ['light', 'dark']) {
      await page.evaluate(theme => document.documentElement.dataset.theme = theme, theme);
      await page.screenshot({ path: path.join(output, `extreme-${theme}.png`) });
    }
    await setVertices([[0, 0], [5, 0], [2.5, .05]]);
    const local = await boardState();
    assert.equal(local.verticesInside, true, JSON.stringify(local));
    assert.ok(local.box[2] - local.box[0] < 20, 'nearly flat inputs preserve a detailed local view');
    assert.match(await page.locator('.figure-readout').textContent(), /Nearly flat triangle/);
    await page.getByRole('button', { name: 'Fit full construction', exact: true }).focus();
    await page.keyboard.press('Enter');
    assert.equal((await boardState()).centresInside, true, 'keyboard fit includes distant centres');
    assert.equal((await boardState()).circleInside, true);
    await page.getByRole('button', { name: 'Focus triangle', exact: true }).click();
    assert.ok((await boardState()).box[2] - (await boardState()).box[0] < 20);
    await page.screenshot({ path: path.join(output, 'near-flat.png') });
    await page.setViewportSize({ width: 390, height: 844 });
    await page.waitForTimeout(150);
    assert.equal((await boardState()).verticesInside, true, 'resizing preserves the useful construction');
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
    await page.screenshot({ path: path.join(output, 'near-flat-mobile.png') });
    await setVertices([[0, 0], [5, 0], [2.5, 0]]);
    assert.match(await page.locator('.figure-readout').textContent(), /collinear/);
    await setVertices([[0, 0], [5, 0], [.8, 2.6]]);
    await page.locator('.figure-play').scrollIntoViewIfNeeded();
    const initial = (await boardState()).box;
    assert.equal(await page.locator('.figure-readout').getAttribute('aria-live'), 'polite');
    assert.equal(await page.locator('.figure-readout').getAttribute('aria-atomic'), 'true');
    await page.locator('.figure-readout').evaluate(node => {
      window.ninePointAnnouncements = 0;
      new MutationObserver(changes => { window.ninePointAnnouncements += changes.length; }).observe(node, { childList: true, subtree: true, characterData: true });
    });
    await page.locator('.figure-play').click(); await page.waitForTimeout(600);
    assert.deepEqual((await boardState()).box, initial, 'animation does not chase moving markers with viewport changes');
    assert.equal(await page.evaluate(() => window.ninePointAnnouncements), 0, 'unchanged status is not announced on every animation frame');
    assert.deepEqual(errors, []);
    console.log(`Nine-point viewport checks passed in Chromium; screenshots: ${output}`);
  } finally { await browser.close(); }
})().catch(error => { console.error(error); process.exitCode = 1; });
