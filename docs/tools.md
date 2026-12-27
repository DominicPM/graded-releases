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
| Read a library's images faster | `graded_cli pack` checks a library, reusing current images, and packs its images into one index and a few segments that later loads read | [Packs](checking.md#packs) |
| Publish a library's pack | `graded_cli share --pack` checks a library and publishes the pack of its images into a shared store under a builder's signature | [Signed packs](checking.md#signed-packs) |
| Fetch the libraries a library requires | `graded_cli fetch` resolves them from library stores, directories or HTTP(S) servers, pinned by `library.lock`, verifies their signed packs and places their sources in `.graded/libraries` | [Fetch](libraries.md#fetch-the-libraries-yours-requires) |
| Publish a library for others to fetch | `graded_cli library publish` writes a library's sources into a library store as a release | [Publish](libraries.md#publish-a-library-into-a-store) |
| Start a fresh checkout from a build machine's packs | `graded_cli share --remote` publishes a library's signed pack into a remote cache under the key of its inputs; `--remote-cache URL` fetches the packs of the libraries a root requires | [Remote caches](checking.md#remote-caches) |
| Reuse proofs a build machine checked | `graded_cli share` publishes signed images into a shared store; other machines install those signed by keys they list | [Signed images](checking.md#trusted-theory-images) |
| Build on the mathematics library | A library's manifest names the libraries its theories import and may pin the Graded release; a check records the prover and libraries used in `library.lock` | [Libraries](libraries.md) |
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

Machines can share checked theories through a shared image store. A builder
runs `graded_cli share --to DIRECTORY --signing-key FILE` with the theories
to publish. Every other machine lists the builder's public key in
`~/.config/graded/trusted-builders` and names the store with
`--shared-images DIRECTORY` or in `~/.config/graded/shared-images`. Its
checks, language server and MCP engines then install the images that key
signed, and report which builder supplied each one. Use `--verify-images` to
compare a builder's images with a fresh check. A remote cache, a directory or an HTTP(S)
server named with `--remote-cache URL` or `GRADED_REMOTE_CACHE`, serves the
signed packs of whole libraries by the exact sources and build they were
checked with; CI publishes them with `graded_cli share --remote`.
