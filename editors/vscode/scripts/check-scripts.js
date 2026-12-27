'use strict';
// Syntax-check every script of the extension, found rather than listed, so
// that a new script cannot be left out.
const fs = require('node:fs');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const root = path.resolve(__dirname, '..');

function scripts(directory) {
  return fs.readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    const file = path.join(directory, entry.name);
    if (entry.isDirectory()) return entry.name === 'node_modules' ? [] : scripts(file);
    return entry.name.endsWith('.js') ? [file] : [];
  });
}

const found = scripts(root).sort();
const failed = found.filter((file) => {
  const result = spawnSync(process.execPath, ['--check', file], { stdio: 'inherit' });
  return result.status !== 0;
});
if (failed.length > 0) {
  for (const file of failed) console.error(`syntax check failed: ${path.relative(root, file)}`);
  process.exit(1);
}
console.log(`${found.length} scripts checked`);
