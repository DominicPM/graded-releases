'use strict';

function reportRows(lines) {
  const rows = [];
  const parents = [];
  for (const line of lines) {
    if (!line.trim()) continue;
    const label = line.trimStart();
    const indent = line.length - label.length;
    if (indent === 0) parents.length = 0;
    if (line === 'Trace:') {
      const section = { line, rows: [] };
      rows.push(section);
      parents.push({ indent, node: section });
    } else if (parents.length) {
      while (parents.length > 1 && parents.at(-1).indent >= indent) parents.pop();
      const node = { line: label };
      (parents.at(-1).node.rows ??= []).push(node);
      parents.push({ indent, node });
    } else {
      rows.push({ line });
    }
  }
  return rows;
}

/** Show the bounded reports published for traced methods. The diagnostic
 * collection owns their lifetime, including replacement after a new check. */
function registerTrace(vscode) {
  const changed = new vscode.EventEmitter();
  const provider = {
    onDidChangeTreeData: changed.event,
    getChildren(report) {
      if (report) return report.rows || [];
      const reports = [];
      for (const [uri, diagnostics] of vscode.languages.getDiagnostics()) {
        for (const diagnostic of diagnostics) {
          const code = diagnostic.code?.value ?? diagnostic.code;
          if (code !== 'proof.trace') continue;
          const [headline, ...lines] = diagnostic.message.trimEnd().split('\n');
          reports.push({ headline, uri, range: diagnostic.range,
            rows: reportRows(lines) });
        }
      }
      return reports;
    },
    getTreeItem(node) {
      if (!node.uri) return new vscode.TreeItem(node.line, node.rows?.length
        ? vscode.TreeItemCollapsibleState.Collapsed : vscode.TreeItemCollapsibleState.None);
      const item = new vscode.TreeItem(node.headline, vscode.TreeItemCollapsibleState.Collapsed);
      item.description = vscode.workspace.asRelativePath(node.uri) + ':' + (node.range.start.line + 1);
      item.tooltip = item.description;
      item.resourceUri = node.uri;
      item.command = { command: 'vscode.open', title: 'Open traced method',
        arguments: [node.uri, { selection: node.range, preserveFocus: true }] };
      return item;
    }
  };
  return [changed, vscode.languages.onDidChangeDiagnostics(() => changed.fire()),
    vscode.window.registerTreeDataProvider('graded.trace', provider)];
}

module.exports = { registerTrace };
