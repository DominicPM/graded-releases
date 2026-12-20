'use strict';

const { gradedCli, launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const { pathToFileURL } = require('node:url');
const root = temporaryDirectory('graded-used-by-browser-');
const source = path.join(root, 'source'), output = path.join(root, 'site');
fs.mkdirSync(source);
const citing = Array.from({ length: 60 }, (_, index) => `/// Citing it, ${index}.\nlemma citing_${index}: shows ⊤ by (rule cited)\n`).join('\n');
fs.writeFileSync(path.join(source, 'Popular.grd'), `/// A fact many others cite.\ntheory Popular where\n\n/// The fact they cite.\nlemma cited: shows ⊤ by truth\n\n${citing}`);
execFileSync(gradedCli,
  ['html', '--cold', '--root', source, '--output', output, 'Popular'], { stdio: 'pipe' });

(async () => {
  const browser = await launchBrowser();
  try {
    const url = pathToFileURL(path.join(output, 'Popular.html')).href;
    const open = async block => {
      const page = await browser.newPage({ viewport: { width: 1200, height: 900 } });
      if (block) await page.route('**/assets/uses/**', route => route.abort());
      await page.goto(url);
      await page.locator('.toggle[aria-controls="uses:fact:Popular.cited"]').click();
      return page;
    };
    const users = page => page.locator('[id="uses:fact:Popular.cited"] li');
    const page = await open(false);
    assert.equal(await users(page).count(), 48, 'the first users are on the page');
    await page.locator('.more-uses').click();
    await page.waitForFunction(() => document.querySelectorAll('[id="uses:fact:Popular.cited"] li').length === 60);
    assert.equal(await page.locator('.more-uses').count(), 0, 'and the rest arrive when asked for');
    assert.equal(await page.evaluate(() => document.activeElement.textContent), 'citing_48', 'focus lands on the first new user');
    await page.close();
    const failing = await open(true);
    await failing.locator('.more-uses').click();
    await failing.locator('.more-uses', { hasText: 'could not be loaded' }).waitFor();
    assert.equal(await users(failing).count(), 48, 'a failure leaves the first users and can be retried');
    assert.equal(await failing.locator('.more-uses').isEnabled(), true);
    await failing.close();
    console.log(`Further users passed: ${root}`);
  } finally { await browser.close(); }
})().catch(error => { console.error(error); process.exitCode = 1; });
