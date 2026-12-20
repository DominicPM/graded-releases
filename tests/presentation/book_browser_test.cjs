'use strict';

const { gradedCli, launchBrowser, requireMathJax, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const { pathToFileURL } = require('node:url');
const { spawnSync } = require('node:child_process');
requireMathJax();
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-book-browser-');
const source = path.join(output, 'chapters'), site = path.join(output, 'site');
fs.mkdirSync(path.join(source, 'nested'), { recursive: true });
const extra = Array.from({ length: 32 }, (_, index) => ({ title: `Topic ${index}`, file: `topic${index}.md` }));
for (const chapter of extra) fs.writeFileSync(path.join(source, chapter.file), `# ${chapter.title}\n`);
fs.writeFileSync(path.join(source, 'book.json'), JSON.stringify({ title: 'A documentation book', chapters: [
  { title: 'Introduction', file: 'README.md' }, { title: 'Nested chapter', file: 'nested/README.md' }, ...extra
] }));
fs.writeFileSync(path.join(source, 'README.md'), '# Introduction\n\nA standalone book with mathematics $x^2 + y^2$.\n\n[Continue](nested/README.md#details)\n');
// The last formula starts beyond the mobile viewport. Its hidden MathML
// must scroll with the table rather than widen the whole page.
const table = [
  '| Domain | Codomain | Regularity | Derivative | Integral | Formula |',
  '| --- | --- | --- | --- | --- | --- |',
  '| Real | Real | Continuous | Constant | Quadratic | $f(x) = x$ |'
].join('\n');
fs.writeFileSync(path.join(source, 'nested/README.md'), '# Nested chapter\n\n## Details\n\nMathematics $\\Omega + \\aleph_0$.\n\n[Back](../README.md#introduction)\n\n```text\n' + 'a_long_identifier_'.repeat(60) + '\n```\n\n' + table + '\n');
const run = (program, args) => {
  const result = spawnSync(program, args, { cwd: repo, encoding: 'utf8' });
  assert.equal(result.status, 0, result.error?.message || result.stdout + result.stderr);
};
run(gradedCli, ['book', '--root', source, '--output', site]);
run(process.execPath, [path.join(repo, 'src/presentation/typeset-site.js'), site, '--jobs', '2']);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((request, response) => {
  const file = path.resolve(site, '.' + decodeURIComponent(new URL(request.url, 'http://localhost').pathname));
  if (!file.startsWith(site + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  response.end(fs.readFileSync(file));
});
async function sharedHeadingStyle(page) {
  const styles = await page.locator('.book-chapter h1').evaluate(heading => {
    const reference = document.createElement('header');
    reference.className = 'theory';
    reference.style.cssText = 'position:fixed;visibility:hidden;pointer-events:none';
    const title = document.createElement('h1');
    title.textContent = 'Reference theory heading';
    reference.append(title); document.body.append(reference);
    const properties = ['fontFamily', 'fontSize', 'fontWeight', 'lineHeight', 'letterSpacing', 'color'];
    const actual = getComputedStyle(heading), expected = getComputedStyle(title);
    const link = getComputedStyle(heading.querySelector('a'));
    const result = { actual: properties.map(key => actual[key]), expected: properties.map(key => expected[key]),
      color: actual.color, linkColor: link.color, decoration: link.textDecorationLine };
    reference.remove(); return result;
  });
  assert.deepEqual(styles.actual, styles.expected, 'chapter and theory titles must share typography');
  assert.equal(styles.linkColor, styles.color, 'heading permalinks must use heading ink');
  assert.equal(styles.decoration, 'none', 'chapter titles must not be styled as prose URLs');
}
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    const bases = [pathToFileURL(site + path.sep).href, `http://127.0.0.1:${server.address().port}/`];
    for (const base of bases) for (const width of [1100, 390]) {
      const context = await browser.newContext({ viewport: { width, height: 840 }, reducedMotion: 'reduce', colorScheme: 'light' });
      const page = await context.newPage();
      const errors = [];
      page.on('pageerror', error => errors.push(error.message));
      await page.goto(base + 'index.html');
      await page.evaluate(() => document.fonts.ready);
      await sharedHeadingStyle(page);
      assert.equal(await page.locator('.toggle-proofs, #graded-search').count(), 0);
      assert.equal(await page.locator('.book-navigation [aria-current="page"]').count(), 1);
      assert.equal(await page.locator('.math svg').count(), 1);
      if (width === 390) {
        await page.locator('.bar .menu').click();
        assert.equal(await page.locator('.bar .menu').getAttribute('aria-expanded'), 'true');
        assert.equal(await page.evaluate(() => Boolean(document.activeElement.closest('#sidebar'))), true);
        const last = page.locator('.book-navigation a').last();
        await last.focus();
        await last.scrollIntoViewIfNeeded();
        const box = await last.boundingBox();
        assert.ok(box.y >= 0 && box.y + box.height <= 840, JSON.stringify(box));
        await page.keyboard.press('Escape');
        assert.equal(await page.locator('.bar .menu').getAttribute('aria-expanded'), 'false');
        assert.equal(await page.locator('.bar .menu').evaluate(button => button === document.activeElement), true);
      }
      await page.getByRole('link', { name: 'Continue', exact: true }).click();
      assert.ok(page.url().endsWith('nested/index.html#details'));
      assert.equal(await page.locator('#details').count(), 1);
      await page.waitForFunction(() => document.querySelector('.outline a.current')?.textContent === 'Details');
      const glyphs = await page.locator('.math svg use').evaluateAll(uses => uses.map(use => ({ href: use.getAttribute('href') || use.getAttribute('xlink:href'), width: use.getBBox().width })));
      assert.ok(glyphs.length > 0);
      assert.ok(glyphs.every(glyph => glyph.width > 0), JSON.stringify(glyphs));
      assert.equal(await page.locator('.book-navigation [aria-current="page"]').textContent(), 'Nested chapter');
      assert.equal(await page.locator('a[rel="prev"]').count(), 1);
      const before = await page.evaluate(() => document.documentElement.dataset.theme);
      await page.locator('.toggle-theme').click();
      assert.notEqual(await page.evaluate(() => document.documentElement.dataset.theme), before);
      await sharedHeadingStyle(page);
      if (width === 390) {
        assert.ok(await page.locator('.doc-table').evaluate(table => table.scrollWidth > table.clientWidth));
      }
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1), true);
      await page.emulateMedia({ media: 'print' });
      assert.equal(await page.locator('.sidebar').isVisible(), false);
      await page.emulateMedia({ media: 'screen' });
      await page.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${width}.png`), fullPage: true });
      await page.getByRole('link', { name: 'Back', exact: true }).click();
      assert.ok(page.url().endsWith('index.html#introduction'));
      assert.deepEqual(errors, []);
      await context.close();
    }
    console.log(`Book: file/HTTP navigation, anchors, mathematics, responsive layout, themes, keyboard and print passed; ${output}`);
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
