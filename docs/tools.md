# Choose a working context

Choose the tool that sees the version you want to check. The language
server can check unsaved changes. An agent can try a proof on a private
branch. A command-line check reads files from disk.

## Match the tool to the task

| Task | What the tool checks or uses | Guide |
| --- | --- | --- |
| Develop a proof in an open buffer | The language server checks a particular document version | [Editor](editor.md) |
| Try alternative proofs and publish edits | The MCP server maintains private branches and checks proposed source | [Agent research](mcp.md) |
| Check an independent project | The CLI loads the named theories and their imports from disk | [Checking and audits](checking.md) |
| Generate OCaml or Rust | The exporter loads the theories in an export profile | [Code export](export.md) |
| Investigate a slow proof | A trace records one bounded attempt | [Profiling](profiling.md) |
| Publish documentation | The handbook uses Markdown. The library site uses checked theories | [Publication](html.md) |

## Keep source, evidence and publication distinct

Suppose you prove a lemma on a private branch after importing an extra
theory. The proof may fail in the destination file if that import is
missing. Check the proposed edit in its destination before applying it.

For repository work, follow [the checked mathematics workflow](../AGENTS.md#checked-mathematics-workflow).
Prepare the exact source with `graded_commit`, apply the returned token
with `graded_apply` and inspect the receipt for each file. A private proof
or a generated source string leaves the file unchanged.

## Share work deliberately

Agents working on the same project can share the editor's language server
or a server running without an editor. Check `graded_status` before
starting a large load. Reuse open contexts and submit long operations as
jobs. If several agents share a
connection, tag your calls and release only the handles you created.
See [handle ownership](mcp.md#handle-ownership).
