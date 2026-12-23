'use strict';

const { gradedCli, launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const http = require('node:http');
const { pathToFileURL } = require('node:url');
const root = temporaryDirectory('graded-search-browser-');
const source = path.join(root, 'source'), output = path.join(root, 'site');
fs.mkdirSync(source);
const conjunction = Array(100).fill('⊤').join(' ∧ ') + ' ∧ rare_tail_token';
fs.writeFileSync(path.join(source, 'SearchArticle.grd'), `/// A concise introduction.
///
/// ${'background '.repeat(50)}
///
/// Later exposition introduces latearticlekeyword.
theory SearchArticle where

/// This section explains sectiononlykeyword.
section Reading

/// A proposition at the end of a long statement.
def rare_tail_token : prop where
  rare_tail_token = ⊤

/// A short declaration summary.
///
/// ${'explanation '.repeat(50)}
///
/// Later declaration prose contains latedeclarationkeyword and $\\alpha\\leq\\beta$.
lemma long_statement:
  assumes premise: ${conjunction}
  shows ${conjunction}
  by assumption

${Array.from({ length: 60 }, (_, index) => `/// One of many.
def plentiful_${index} : prop where
  plentiful_${index} = ⊤
`).join('\n')}`);
execFileSync(gradedCli,
  ['html', '--cold', '--root', source, '--output', output, 'SearchArticle'], { stdio: 'pipe' });
const server = http.createServer((req, res) => {
  const file = path.resolve(output, '.' + decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  res.setHeader('Content-Type', ({ '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml' })[path.extname(file)] || 'application/octet-stream');
  res.end(fs.readFileSync(file));
});
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [pathToFileURL(output).href, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1200, height: 900 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/SearchArticle.html`);
      await page.evaluate(() => document.fonts.ready);
      const input = page.locator('#graded-search');
      for (const [query, target] of [['latearticlekeyword', 'SearchArticle'], ['sectiononlykeyword', 'SearchArticle'],
        ['latedeclarationkeyword', 'long_statement'], ['rare_tail_token', 'long_statement']]) {
        await input.fill(query);
        const result = page.locator('#graded-results [role="option"]').filter({ has: page.locator('.name b', { hasText: target }) });
        await result.first().waitFor({ state: 'visible' });
        assert.ok(await result.first().locator('mark').count(), 'matching text is highlighted');
        for (const snippet of await result.first().locator('.statement, .gloss').allTextContents()) assert.ok(snippet.length <= 162, 'result snippets stay compact');
      }
      // Statements are searched by their tokens: symbols need no spaces around
      // them, and a word is found only from its start.
      await input.fill('∧rare');
      await page.waitForFunction(() => [...document.querySelectorAll('#graded-results .statement mark')]
        .some(mark => mark.textContent === '∧ rare' && mark.closest('a').querySelector('.name b').textContent === 'long_statement'));
      assert.equal(await page.locator('#graded-results [role="option"]').count(), 1, 'only the statement with the sequence matches');
      await input.fill('ackground');
      await page.locator('#graded-results .empty').waitFor({ state: 'visible' });
      await input.fill('latedeclarationkeyword');
      await page.waitForFunction(() => document.querySelector('#graded-results .gloss mark')?.textContent === 'latedeclarationkeyword');
      for (const theme of ['light', 'dark']) {
        await page.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        await page.screenshot({ path: path.join(root, `search-${theme}-${base.startsWith('file:') ? 'file' : 'http'}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 844 });
      assert.ok(await input.evaluate(element => element.getBoundingClientRect().width) >= 150, 'focused mobile search has room for a readable query');
      const visibleHit = await page.locator('#graded-results .gloss mark').first().evaluate(mark => {
        const range = document.createRange(); range.selectNodeContents(mark);
        const hit = range.getBoundingClientRect(), snippet = mark.closest('.gloss').getBoundingClientRect();
        return hit.bottom <= snippet.bottom + 1 && hit.left >= snippet.left - 1 && hit.right <= snippet.right + 1;
      });
      await page.screenshot({ path: path.join(root, 'search-mobile.png') });
      assert.ok(visibleHit, 'the matching article words remain visible in the mobile snippet; screenshot: ' + root);
      await page.screenshot({ path: path.join(root, 'search-mobile.png') });
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
      assert.deepEqual(errors, []);
      await page.close();
    }
    // An index that cannot be loaded is reported as such, not as finding nothing.
    const page = await browser.newPage({ viewport: { width: 1200, height: 900 } });
    await page.route('**/assets/search-index.js', route => route.abort());
    await page.goto(`http://127.0.0.1:${server.address().port}/SearchArticle.html`);
    await page.locator('#graded-search').fill('long');
    await page.locator('#graded-results .empty', { hasText: 'could not be loaded' }).waitFor();
    assert.equal(await page.locator('#graded-results .empty').textContent(), 'The search index could not be loaded.');
    await page.close();
    // A query loads the shard of terms for its word and the texts of what it
    // shows, not every text.
    const port = server.address().port, textShards = fs.readdirSync(path.join(output, 'assets/search/text')).length;
    const shardsRead = async (block, query, ready, argument) => {
      const page = await browser.newPage({ viewport: { width: 1200, height: 900 } });
      const requested = [];
      page.on('request', request => requested.push(new URL(request.url()).pathname));
      await page.route(url => block.some(part => url.pathname.includes(part)), route => route.abort());
      await page.goto(`http://127.0.0.1:${port}/SearchArticle.html`);
      await page.locator('#graded-search').fill(query);
      await page.waitForFunction(ready, argument);
      const outcome = { requested, text: await page.locator('#graded-results').textContent() };
      await page.close();
      return outcome;
    };
    const found = name => [...document.querySelectorAll('#graded-results .name b')].some(b => b.textContent === name)
      && !!document.querySelector('#graded-results .gloss, #graded-results .count');
    let outcome = await shardsRead([], 'latedeclarationkeyword', found, 'long_statement');
    assert.deepEqual(outcome.requested.filter(file => file.includes('/assets/search/terms/')), ['/assets/search/terms/6c61.js']);
    assert.ok(outcome.requested.filter(file => file.includes('/assets/search/text/')).length <= 1, 'only the shown result\'s text is read');
    // A shard of terms that fails is made up for by reading every text.
    outcome = await shardsRead(['/assets/search/terms/'], 'latedeclarationkeyword', found, 'long_statement');
    assert.equal(outcome.requested.filter(file => file.includes('/assets/search/text/')).length, textShards);
    assert.ok(!outcome.text.includes('could not be loaded'), outcome.text);
    // Texts that fail are announced: unsearched where they were needed to
    // search, and unshown where only to show.
    outcome = await shardsRead(['/assets/search/terms/', '/assets/search/text/'], 'latedeclarationkeyword', () => document.querySelector('#graded-results .empty')?.textContent.startsWith('No declaration'));
    assert.equal(outcome.text, 'No declaration matches. Some statements and documentation could not be loaded, so they were not searched.');
    outcome = await shardsRead(['/assets/search/text/'], 'latedeclarationkeyword', found, 'long_statement');
    assert.ok(outcome.text.endsWith('Some statements and documentation could not be loaded, so they are not shown.'), outcome.text);
    // The keyboard reaches further results through the list itself.
    const more = await browser.newPage({ viewport: { width: 1200, height: 900 } });
    await more.goto(`http://127.0.0.1:${port}/SearchArticle.html`);
    await more.locator('#graded-search').fill('plentiful');
    const options = more.locator('#graded-results-list [role="option"]');
    await more.locator('#graded-results .more').waitFor();
    assert.equal(await options.count(), 51, 'a first page of results and the way to more');
    assert.match(await more.locator('#graded-results .more').getAttribute('aria-label'), /^Show more matches, \d+ remaining$/, 'the way to more says how much more');
    await more.locator('#graded-search').press('ArrowUp');
    assert.equal(await more.locator('#graded-results .more').getAttribute('aria-selected'), 'true');
    await more.locator('#graded-search').press('Enter');
    await more.waitForFunction(() => document.querySelectorAll('#graded-results-list [role="option"]').length > 51);
    assert.equal(await more.locator('#graded-results').isVisible(), true);
    await more.close();
    // Passing through the box fetches nothing; a query says while it waits.
    const waiting = await browser.newPage({ viewport: { width: 1200, height: 900 } });
    const fetched = [];
    waiting.on('request', request => fetched.push(new URL(request.url()).pathname));
    let releaseIndex;
    const indexHeld = new Promise(resolve => { releaseIndex = resolve; });
    await waiting.route('**/assets/search-index.js', async route => { await indexHeld; await route.continue(); });
    await waiting.goto(`http://127.0.0.1:${port}/SearchArticle.html`);
    await waiting.locator('#graded-search').focus();
    await waiting.waitForTimeout(50);
    assert.ok(!fetched.includes('/assets/search-index.js'), 'focus alone fetches no index');
    await waiting.locator('#graded-search').fill('long');
    await waiting.locator('#graded-results .empty', { hasText: 'Loading the search index' }).waitFor();
    releaseIndex();
    await waiting.locator('#graded-results [role="option"]').first().waitFor();
    await waiting.close();
    // Enter pressed before the results of what was typed follow those results.
    const entering = await browser.newPage({ viewport: { width: 1200, height: 900 } });
    await entering.goto(`http://127.0.0.1:${port}/SearchArticle.html`);
    await entering.locator('#graded-search').fill('latedeclarationkeyword');
    await entering.locator('#graded-results .gloss mark').first().waitFor();
    await entering.route('**/assets/search/terms/**', route => setTimeout(() => route.continue(), 300));
    await entering.locator('#graded-search').fill('plentiful');
    await entering.locator('#graded-search').press('Enter');
    await entering.waitForURL(/#.*plentiful/);
    await entering.close();
    // A search still under way when the results are closed does not reopen them.
    const closing = await browser.newPage({ viewport: { width: 1200, height: 900 } });
    await closing.route('**/assets/search/terms/**', route => setTimeout(() => route.continue(), 300));
    await closing.goto(`http://127.0.0.1:${port}/SearchArticle.html`);
    await closing.locator('#graded-search').fill('long');
    await closing.locator('#graded-search').press('Escape');
    await closing.waitForTimeout(600);
    assert.equal(await closing.locator('#graded-results').isHidden(), true, 'the closed results stay closed');
    await closing.close();
    console.log(`Full article search passed over file:// and HTTP; screenshots: ${root}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
