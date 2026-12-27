"""Exercise the actual MCP and LSP transports without an SDK or mock kernel."""
import atexit
import hashlib
import json
import os
import pathlib
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import weakref


MCP = str(pathlib.Path(sys.argv.pop(1)).resolve())
LSP = str(pathlib.Path(sys.argv.pop(1)).resolve())
# The command-line tool built beside the server.
CLI = str(pathlib.Path(MCP).with_name("graded_cli.exe"))

# Waiting on the servers is bounded only to stop a hung test: no machine load
# delays a correct run this many seconds, so reaching it means the awaited
# message or state will never come.
PATIENCE = 600

# The servers' sockets go to a runtime directory of this test's own, never
# beside those of the user's servers. It is in /tmp because a socket's path is
# limited to about 100 bytes.
RUNTIME = tempfile.mkdtemp(prefix="graded-sockets-", dir="/tmp")
atexit.register(shutil.rmtree, RUNTIME, ignore_errors=True)
os.environ["XDG_RUNTIME_DIR"] = RUNTIME


def socket_path(root, suffix=".sock"):
    """Where an authority of a library root listens, its directory made."""
    directory = pathlib.Path(RUNTIME) / f"graded-{os.getuid()}"
    directory.mkdir(mode=0o700, exist_ok=True)
    return directory / (hashlib.md5(str(root.resolve()).encode()).hexdigest() + suffix)


JSON_TYPES = {
    "object": lambda value: isinstance(value, dict),
    "array": lambda value: isinstance(value, list),
    "string": lambda value: isinstance(value, str),
    "integer": lambda value: isinstance(value, int) and not isinstance(value, bool),
    "number": lambda value: isinstance(value, (int, float)) and not isinstance(value, bool),
    "boolean": lambda value: isinstance(value, bool),
    "null": lambda value: value is None,
}


def schema_mismatches(schema, value, path="result"):
    """Where a value departs from the JSON Schema a tool declares for it.
    Beyond the schema's own rules, an object whose schema lists its
    properties may have no member the schema does not declare, unless the
    schema gives additionalProperties: the declared output must describe
    what is returned, not merely admit it."""
    if not isinstance(schema, dict):
        return []
    for combinator in ("anyOf", "oneOf"):
        if combinator in schema:
            branches = [schema_mismatches(branch, value, path) for branch in schema[combinator]]
            if all(branches):
                return [f"{path}: matches none of {combinator}: " + "; ".join(branch[0] for branch in branches)]
    declared = schema.get("type")
    if declared is not None:
        types = declared if isinstance(declared, list) else [declared]
        if not any(JSON_TYPES[kind](value) for kind in types):
            return [f"{path}: {json.dumps(value)[:80]} is not of type {declared}"]
    if "enum" in schema and value not in schema["enum"]:
        return [f"{path}: {json.dumps(value)[:80]} is not one of {schema['enum']}"]
    if "const" in schema and value != schema["const"]:
        return [f"{path}: {json.dumps(value)[:80]} is not {json.dumps(schema['const'])}"]
    mismatches = []
    if isinstance(value, dict):
        properties = schema.get("properties", {})
        extra = schema.get("additionalProperties")
        for name in schema.get("required", []):
            if name not in value:
                mismatches.append(f"{path}: the required member {name} is missing")
        for name, member in value.items():
            if name in properties:
                mismatches += schema_mismatches(properties[name], member, f"{path}.{name}")
            elif isinstance(extra, dict):
                mismatches += schema_mismatches(extra, member, f"{path}.{name}")
            elif extra is False or ("properties" in schema and extra is None):
                mismatches.append(f"{path}: the member {name} is not declared")
    if isinstance(value, list) and isinstance(schema.get("items"), dict):
        for index, item in enumerate(value):
            mismatches += schema_mismatches(schema["items"], item, f"{path}[{index}]")
    return mismatches


class Client:
    def __init__(self, root, lsp=False, grace=PATIENCE, options=()):
        self.lsp = lsp
        self.output_schemas = None
        self.serial = 0
        self.responses = queue.Queue()
        self.seen = []
        # Each server starts with an empty theory image store of its own, so
        # that it checks its imports from source and never touches the user's
        # cache: a fixture's theories have the same keys in every test.
        # It is removed when the client closes, or else when the client is
        # collected, as one whose server a test ended itself is.
        self.cache = tempfile.mkdtemp(prefix="graded-mcp-cache-")
        self.remove_cache = weakref.finalize(self, shutil.rmtree, self.cache, ignore_errors=True)
        environment = dict(os.environ, XDG_CACHE_HOME=self.cache)
        # By default, a research operation is never abandoned for being starved.
        self.process = subprocess.Popen(
            [LSP if lsp else MCP, "--root", str(root), "--research-grace", str(grace), *options],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=environment,
        )
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()
        try:
            self.initialized = self.request("initialize", {} if lsp else {
                "protocolVersion": "2025-11-25", "capabilities": {},
                "clientInfo": {"name": "graded-dogfood", "version": "1"},
            })
            self.send("initialized" if lsp else "notifications/initialized")
        except Exception:
            self.process.kill()
            self.process.wait()
            error = self.process.stderr.read().decode()
            self.process.stdin.close()
            self.process.stdout.close()
            self.process.stderr.close()
            raise AssertionError("server initialization failed: " + error)

    def read(self):
        try:
            while True:
                line = self.process.stdout.readline()
                if not line:
                    return
                if self.lsp:
                    length = int(line.decode().split(":", 1)[1])
                    while self.process.stdout.readline().strip():
                        pass
                    line = self.process.stdout.read(length)
                self.responses.put(json.loads(line))
        except Exception as error:
            self.responses.put(error)

    def write(self, message):
        data = json.dumps(message).encode()
        wire = (f"Content-Length: {len(data)}\r\n\r\n".encode() + data
                if self.lsp else data + b"\n")
        self.process.stdin.write(wire)
        self.process.stdin.flush()

    def send(self, method, params=None):
        self.write({"jsonrpc": "2.0", "method": method, "params": params or {}})

    def next(self, predicate, timeout=PATIENCE):
        deadline = time.monotonic() + timeout
        while True:
            message = self.responses.get(timeout=max(0.01, deadline - time.monotonic()))
            if isinstance(message, Exception):
                raise message
            self.seen.append(message)
            if predicate(message):
                return message

    def send_request(self, method, params):
        """Send a request without awaiting its response; return its ID."""
        self.serial += 1
        self.write({"jsonrpc": "2.0", "id": self.serial, "method": method, "params": params})
        return self.serial

    def answered(self, request):
        return any(message.get("id") == request for message in self.seen)

    def request(self, method, params):
        self.serial += 1
        self.write({"jsonrpc": "2.0", "id": self.serial, "method": method, "params": params})
        response = self.next(lambda message: message.get("id") == self.serial)
        if "error" in response:
            raise AssertionError(response)
        return response["result"]

    def call(self, name, **arguments):
        result = self.request("tools/call", {"name": name, "arguments": arguments})
        if result.get("isError"):
            raise AssertionError(result)
        self.conforms(name, result["structuredContent"])
        return result["structuredContent"]

    def conforms(self, name, structured):
        """Check a successful result against the output schema its tool
        declares, which is built apart from the result."""
        if self.lsp:
            return
        if self.output_schemas is None:
            self.output_schemas = {tool["name"]: tool["outputSchema"]
                                   for tool in self.request("tools/list", {})["tools"]}
        mismatches = schema_mismatches(self.output_schemas[name], structured)
        if mismatches:
            raise AssertionError(f"{name} returned what its output schema does not declare:\n  "
                                 + "\n  ".join(mismatches[:20]))

    def failure(self, name, **arguments):
        result = self.request("tools/call", {"name": name, "arguments": arguments})
        if not result["isError"]:
            raise AssertionError(result)
        return result["structuredContent"]

    def error(self, name, **arguments):
        return self.failure(name, **arguments)["error"]

    def await_job(self, job):
        """Poll a job, waiting for it to finish."""
        result = self.call("graded_manage", action="poll", handle=job, waitSeconds=PATIENCE, seconds=PATIENCE)
        assert result["status"] != "running", result
        return result

    def close(self):
        """Close the connection, await a clean exit and return what the server
        wrote on standard error."""
        if self.process.stdin.closed:
            return ""
        if self.lsp and self.process.poll() is None:
            self.request("shutdown", {})
            self.send("exit")
        self.process.stdin.close()
        try:
            self.process.wait(timeout=PATIENCE)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
            raise
        stderr = self.process.stderr.read().decode()
        self.process.stdout.close()
        self.process.stderr.close()
        self.remove_cache()
        assert self.process.returncode == 0, stderr
        return stderr


class ResearchTests(unittest.TestCase):
    # A research root here has no prelude, so a fixture's datatype gives a
    # constructor an argument: an enumeration numbers its constructors by
    # the prelude's natural numerals.
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-mcp-")
        self.root = pathlib.Path(self.temp.name).resolve()
        self.client = Client(self.root)
        self.context = self.client.call("graded_context")["context"]

    def tearDown(self):
        self.client.close()
        self.temp.cleanup()

    def goal(self, declaration):
        return self.client.call("graded_formulate", context=self.context,
                                declaration=declaration)["branch"]

    def test_branching_replay_and_materialization(self):
        initial = self.goal("lemma identity: shows p ==> p")
        first = self.client.call("graded_experiment", branch=initial, method="auto")
        second = self.client.call("graded_experiment", branch=initial, method="auto")
        self.assertEqual(first["status"], "proved")
        self.assertEqual(self.client.call("graded_inspect", handle=initial)["status"], "open")
        comparison = self.client.call("graded_compare", left=first["branch"], right=second["branch"])
        self.assertTrue(comparison["sameTargetAndAllowance"])
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=first["branch"])["checkpoint"]
        self.assertEqual(self.client.call("graded_manage", action="restore", checkpoint=recipe)["status"], "proved")
        text = self.client.call("graded_materialize", branch=first["branch"])["source"]
        uri = (self.root / "Example.grd").as_uri()
        prepared = self.client.call("graded_commit", action="prepare", uri=uri,
                                    text="theory Example where\n" + text + "\n")
        self.assertFalse((self.root / "Example.grd").exists())
        for _ in range(2):
            receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="first")
            self.assertEqual(receipt["status"], "applied")
        self.assertIn("different idempotency", self.client.error("graded_apply", token=prepared["token"], idempotencyKey="second"))

    def test_a_retried_application_reports_the_recorded_outcome(self):
        path = self.root / "Retried.grd"
        prepared = self.client.call("graded_commit", action="prepare", uri=path.as_uri(), text="theory Retried where\n")
        self.client.call("graded_apply", token=prepared["token"], idempotencyKey="retried")
        record, = (self.root / ".graded" / "commits").glob("*.json")
        self.assertEqual(record.stat().st_mode & 0o777, 0o600)
        # A new connection does not know the token, but a retry with the same
        # key learns the outcome recorded on disk.
        self.client.close()
        self.client = Client(self.root)
        def retry(key="retried"):
            return self.client.call("graded_apply", token=prepared["token"], idempotencyKey=key)
        replay = retry()
        self.assertEqual((replay["status"], replay["replayed"]), ("applied", True))
        self.assertEqual(replay["edits"], [{"uri": path.as_uri(), "status": "applied", "unchanged": True}])
        path.write_text(path.read_text() + "\n")
        self.assertFalse(retry()["edits"][0]["unchanged"])
        self.assertIn("unknown or released", self.client.error(
            "graded_apply", token=prepared["token"], idempotencyKey="other"))
        other = self.client.call("graded_commit", action="prepare", uri=path.as_uri(), text="theory Retried where\n")
        self.assertIn("another edit", self.client.error(
            "graded_apply", token=other["token"] + "0", idempotencyKey="retried"))

    def test_oversized_application_record_is_refused_before_writing(self):
        path = self.root / "BoundedReceipt.grd"
        prepared = self.client.call("graded_commit", action="prepare", uri=path.as_uri(),
                                    text="theory BoundedReceipt where\n")
        failure = self.client.failure("graded_apply", token=prepared["token"],
                                      idempotencyKey="x" * (1024 * 1024))
        self.assertEqual(failure["code"], "commit.record_too_large")
        self.assertFalse(path.exists())
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="bounded")
        self.assertEqual(receipt["status"], "applied")

    def test_failed_application_intent_is_reported_before_writing_and_retried(self):
        for batch in (False, True):
            name = "BatchRecord" if batch else "SingleRecord"
            path = self.root / (name + ".grd")
            edit = {"uri": path.as_uri(), "text": "theory " + name + " where\n"}
            arguments = {"edits": [edit]} if batch else edit
            prepared = self.client.call("graded_commit", action="prepare", **arguments)
            records = self.root / ".graded" / "commits"
            records.mkdir(parents=True, exist_ok=True)
            records.chmod(0o500)
            try:
                self.client.failure("graded_apply", token=prepared["token"], idempotencyKey=name)
                self.assertFalse(path.exists())
            finally:
                records.chmod(0o700)
            receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey=name)
            self.assertEqual(receipt["status"], "applied")
            self.client.close()
            self.client = Client(self.root)
            replay = self.client.call("graded_apply", token=prepared["token"], idempotencyKey=name)
            self.assertTrue(replay["replayed"])
            self.assertTrue(replay["edits"][0]["unchanged"])

    def test_live_tokens_cannot_reuse_a_durable_application_key(self):
        first = self.root / "First.grd"
        second = self.root / "Second.grd"
        a = self.client.call("graded_commit", action="prepare", uri=first.as_uri(), text="theory First where\n")
        b = self.client.call("graded_commit", action="prepare", uri=second.as_uri(), text="theory Second where\n")
        self.client.call("graded_apply", token=a["token"], idempotencyKey="shared")
        self.assertIn("another edit", self.client.error(
            "graded_apply", token=b["token"], idempotencyKey="shared"))
        self.assertFalse(second.exists())
        # Another authority with a live token must obey the same binding.
        other = Client(self.root)
        try:
            c = other.call("graded_commit", action="prepare", uri=second.as_uri(), text="theory Second where\n")
            self.assertIn("another edit", other.error(
                "graded_apply", token=c["token"], idempotencyKey="shared"))
            replay = other.call("graded_apply", token=a["token"], idempotencyKey="shared")
            self.assertTrue(replay["replayed"])
            self.assertEqual(replay["edits"][0]["uri"], first.as_uri())
        finally:
            other.close()
        self.assertFalse(second.exists())

    def test_handles_are_listed_and_released_together(self):
        kept = self.client.call("graded_context")["context"]
        goal = self.goal("lemma identity: shows p ==> p")
        listed = self.client.call("graded_inspect", view="handles")["handles"]
        self.assertEqual({(entry["handle"], entry["kind"]) for entry in listed} >= {(kept, "context"), (goal, "branch")}, True)
        self.assertEqual(next(entry for entry in listed if entry["handle"] == goal)["status"], "open")
        self.assertIn("unknown or released", self.client.error("graded_manage", action="release", handles=[goal, "absent"]))
        self.assertEqual(self.client.call("graded_inspect", handle=goal)["status"], "open")
        self.assertIn("exactly one of handles or allExcept", self.client.error("graded_manage", action="release"))
        released = self.client.call("graded_manage", action="release", allExcept=[kept])["released"]
        self.assertIn(goal, released)
        self.assertEqual([entry["handle"] for entry in self.client.call("graded_inspect", view="handles")["handles"]], [kept])

    def test_client_tags_keep_shared_handles_apart(self):
        first = self.client.call("graded_context", client="first")["context"]
        second = self.client.call("graded_context", client="second")["context"]
        self.assertIn("created by client second", self.client.error("graded_inspect", handle=second, client="first"))
        self.assertIn("client first, client second", self.client.error("graded_manage", action="release", allExcept=[]))
        released = self.client.call("graded_manage", action="release", allExcept=[], client="first")["released"]
        self.assertEqual(released, [first])
        self.assertEqual(self.client.call("graded_manage", action="release", handles=[second])["released"], [second])

    def test_facts_are_paged_with_grade_labels_and_theory_locations(self):
        (self.root / "Paged.grd").write_text("theory Paged where\n" + "".join(
            f"lemma paged_{n}: shows ⊤ by truth\n" for n in range(30)))
        context = self.client.call("graded_context", theory="Paged")["context"]
        first = self.client.call("graded_inspect", handle=context, view="facts", query="paged")
        self.assertEqual((len(first["items"]), first["total"], first["nextOffset"]), (20, 30, 20))
        rest = self.client.call("graded_inspect", handle=context, view="facts", query="paged", offset=20, limit=100)
        self.assertEqual(len(rest["items"]), 10)
        self.assertNotIn("nextOffset", rest)
        self.assertEqual({item["name"] for item in first["items"] + rest["items"]}, {f"Paged.paged_{n}" for n in range(30)})
        item = rest["items"][0]
        self.assertIsInstance(item["grade"], str)
        self.assertEqual(item["locations"][0]["theory"], "Paged")
        self.assertEqual(set(item["locations"][0]["range"]), {"start", "end"})
        detailed = self.client.call("graded_inspect", handle=context, view="facts", query="paged", limit=1, gradeDetails=True)
        self.assertEqual(set(detailed["items"][0]["grade"]), {"label", "world"})
        self.assertIn("limit: expected an integer from 1 to 100",
                      self.client.error("graded_inspect", handle=context, view="facts", limit=101))

    def test_successful_handle_attempts_do_not_accumulate_after_release(self):
        before = self.client.call("graded_status")["workspaceObjects"]
        for _ in range(32):
            context = self.client.call("graded_context")["context"]
            self.client.call("graded_manage", action="release", handles=[context])
        status = self.client.call("graded_status")
        self.assertEqual(status["workspaceObjects"], before)
        self.assertEqual(status["pendingHandleAttempts"], 0)

    def test_a_refused_application_leaves_its_key_free(self):
        first = self.root / "First.grd"
        first.write_text("theory First where\n")
        refused = self.client.call("graded_commit", action="prepare", uri=first.as_uri(), text="theory First where\n\n")
        first.write_text("theory First where\n\n\n")
        self.assertIn("destination changed", self.client.error(
            "graded_apply", token=refused["token"], idempotencyKey="reused"))
        second = self.root / "Second.grd"
        other = self.client.call("graded_commit", action="prepare", uri=second.as_uri(), text="theory Second where\n")
        receipt = self.client.call("graded_apply", token=other["token"], idempotencyKey="reused")
        self.assertEqual(receipt["status"], "applied")
        self.assertIn("another edit", self.client.error(
            "graded_apply", token=refused["token"], idempotencyKey="reused"))

    def test_concurrent_authorities_apply_one_token_under_a_key(self):
        other = Client(self.root)
        paths = [self.root / "First.grd", self.root / "Second.grd"]
        try:
            clients = [self.client, other]
            prepared = [client.call("graded_commit", action="prepare", uri=path.as_uri(),
                                    text="theory " + path.stem + " where\n")
                        for client, path in zip(clients, paths)]
            start = threading.Barrier(2)
            results = queue.Queue()
            def apply(index):
                start.wait(timeout=PATIENCE)
                try:
                    result = clients[index].request("tools/call", {"name": "graded_apply", "arguments": {
                        "token": prepared[index]["token"], "idempotencyKey": "racing"}})
                    results.put((index, result))
                except Exception as error:
                    results.put((index, error))
            threads = [threading.Thread(target=apply, args=(index,)) for index in range(2)]
            for thread in threads:
                thread.start()
            for thread in threads:
                thread.join(timeout=PATIENCE)
                self.assertFalse(thread.is_alive(), "application did not finish")
            outcomes = [results.get(timeout=PATIENCE) for _ in threads]
            for _, outcome in outcomes:
                self.assertIsInstance(outcome, dict)
            winners = [index for index, outcome in outcomes if not outcome.get("isError")]
            self.assertEqual(len(winners), 1, outcomes)
            for index, path in enumerate(paths):
                self.assertEqual(path.exists(), index == winners[0])
            loser, = [outcome for _, outcome in outcomes if outcome.get("isError")]
            self.assertIn("another edit", loser["structuredContent"]["error"])
        finally:
            other.close()

    def test_conditional_collaboration_and_circular_helper_rejection(self):
        goal = self.goal("lemma target: shows ⊤")
        conditional = self.client.call("graded_experiment", branch=goal,
            commands="presume h: ⊤\nshow ⊤ by (exact h)")
        self.assertEqual(conditional["status"], "open")
        self.assertEqual(conditional["goalCount"], 1)
        helper = self.goal("lemma helper: shows ⊤")
        helper = self.client.call("graded_experiment", branch=helper, method="truth")
        joined = self.client.call("graded_compose", branch=conditional["branch"], proof=helper["branch"])
        self.assertEqual(joined["status"], "proved")
        self.assertNotIn("context", joined)
        self.assertEqual(joined["goalCount"], 0)

        bad = self.goal("lemma bad: shows ⊥")
        pending = self.client.call("graded_experiment", branch=bad,
            commands="presume h: ⊥\nshow ⊥ by (exact h)")
        self.client.error("graded_experiment", branch=pending["branch"], method="exact h")
        self.client.error("graded_materialize", branch=pending["branch"])

    def test_formulated_assumptions_are_bundled_as_assms(self):
        helper = self.goal("lemma helper: fixes a b c : prop assumes a and middle: b and c shows c ∧ a")
        helper = self.client.call("graded_experiment", branch=helper,
            commands="from assms(3) assms(1) show c ∧ a by iprover")
        self.assertEqual(helper["status"], "proved")
        target = self.goal("lemma target: fixes p q r : prop assumes p and q and r shows r ∧ p ∧ q")
        joined = self.client.request("tools/call", {"name": "graded_compose", "arguments": {
            "branch": target, "proof": helper["branch"], "mode": "have", "name": "helper"}})["structuredContent"]
        final = self.client.call("graded_experiment", branch=joined["branch"],
            commands="show ?thesis using helper[of p q r] assms by iprover")
        self.assertEqual(final["status"], "proved")

    def test_private_names_materialize_into_a_different_theory(self):
        # The loaded theory's namespace contains both imported and new names.
        # Relocating a namespace prefix indiscriminately corrupts retained.def.
        (self.root / "Base.grd").write_text(
            "theory Base where\ndef retained : α → α where retained x = x\n")
        base = self.client.call("graded_context", theory="Base")["context"]
        scratch = self.client.call("graded_context", context=base, declarations=
            "section Base.Inner.identity.def\n"
            "// Base.Inner.identity.def stays literal in this comment.\n"
            "namespace Inner where\n"
            "/// The private identity.\n"
            "def identity : α → α where identity x = Base.retained x\nend\n"
            'notation literal : "Base.Inner.identity" at 1001 = Base.Inner.identity (⊤)')["context"]
        # The dotted literal is one token, read as the notation, so the
        # statement names the constant relative to the theory's namespace.
        goal = self.client.call("graded_formulate", context=scratch,
            declaration="lemma computes: shows Inner.identity x = x")["branch"]
        facts = self.client.call("graded_inspect", handle=goal, view="facts", query="Inner.identity.def")
        reference = facts["items"][0]["reference"]
        self.assertEqual(reference, "Base.Inner.identity.def")
        proved = self.client.call("graded_experiment", branch=goal,
            method="simp add: " + reference + " Base.retained.def")["branch"]
        # Replay must retain the boundary between imported and private names.
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=proved)["checkpoint"]
        proved = self.client.call("graded_manage", action="restore", checkpoint=recipe)["branch"]
        rendered = self.client.call("graded_materialize", branch=proved, theory="Destination", format="document")
        self.assertIn("Destination.Inner.identity.def Base.retained.def", rendered["document"])
        self.assertIn("section Base.Inner.identity.def", rendered["document"])
        self.assertIn("// Base.Inner.identity.def stays literal", rendered["document"])
        self.assertIn('"Base.Inner.identity" at 1001 = Destination.Inner.identity', rendered["document"])
        self.assertIn("open import Base", rendered["document"])
        self.assertFalse(rendered["destinationChecked"])
        path = self.root / "Destination.grd"
        prepared = self.client.call("graded_commit", action="prepare", uri=path.as_uri(), text=rendered["document"])
        self.assertTrue(prepared["importable"])
        self.assertFalse(path.exists())
        self.client.call("graded_apply", token=prepared["token"], idempotencyKey="relocate")
        self.assertEqual(path.read_text(), rendered["document"])

    def test_private_context_combines_imports_with_shared_ancestors(self):
        (self.root / "Base.grd").write_text("theory Base where data flag = Off | On nat ")
        (self.root / "Left.grd").write_text("theory Left where import Base  lemma left: shows Base.Off = Base.Off by refl ")
        (self.root / "Right.grd").write_text("theory Right where import Base  lemma right: shows Base.On = Base.On by refl ")
        context = self.client.call("graded_context", imports=["Left", "Right"])["context"]
        goal = self.client.call("graded_formulate", context=context,
            declaration="lemma both: shows Base.Off = Base.Off ∧ Base.On = Base.On")["branch"]
        result = self.client.call("graded_experiment", branch=goal, method="iprover only: Left.left Right.right")
        self.assertEqual(result["status"], "proved")
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=result["branch"])["checkpoint"]
        restored = self.client.call("graded_manage", action="restore", checkpoint=recipe)
        self.assertEqual(restored["status"], "proved")
        rendered = self.client.call("graded_materialize", branch=restored["branch"], theory="Combined", format="document")
        self.assertIn("open import Left\nopen import Right", rendered["document"])
        self.assertTrue(self.client.call("graded_commit", action="prepare",
            uri=(self.root / "Combined.grd").as_uri(), text=rendered["document"])["importable"])

    def test_declarations_are_checked_into_a_fresh_imports_context(self):
        (self.root / "Base.grd").write_text("theory Base where data flag = Off | On nat ")
        # Declarations supplied with imports extend the fresh context; a lemma
        # declared there is a usable fact, and a bad declaration is rejected.
        context = self.client.call("graded_context", imports=["Base"],
            declarations="lemma off_refl: shows Off = Off by refl")["context"]
        goal = self.client.call("graded_formulate", context=context,
            declaration="lemma again: shows Off = Off")["branch"]
        result = self.client.call("graded_experiment", branch=goal, method="rule off_refl")
        self.assertEqual(result["status"], "proved")
        # The diagnostic is located in the declarations as the agent wrote
        # them, never in the scratch theory that wraps them.
        declarations = "lemma bad: shows Missing = Missing by refl"
        failure = self.client.failure("graded_context", imports=["Base"], declarations=declarations)
        location = failure["diagnostic"]["location"]
        self.assertEqual(location["argument"], "declarations")
        self.assertNotIn("uri", location)
        start, end = location["range"]["start"], location["range"]["end"]
        self.assertEqual((start["line"], end["line"]), (0, 0))
        self.assertEqual(declarations[start["character"]:end["character"]], "refl")
        self.assertTrue(failure["error"].startswith("declarations:1:%d: " % (start["character"] + 1)))
        self.assertEqual(failure["code"], failure["diagnostic"]["code"])
        self.assertIn("uri", self.client.error("graded_context", uri=(self.root / "Base.grd").as_uri(),
            declarations="lemma x: shows Off = Off by refl"))

    def test_context_rejects_conflicting_selectors_and_orphan_positions(self):
        selectors = {"theory": "Base", "imports": [], "context": self.context,
                     "uri": (self.root / "Base.grd").as_uri()}
        for index, first in enumerate(selectors):
            for second in list(selectors)[index + 1:]:
                with self.subTest(first=first, second=second):
                    self.assertIn("not both", self.client.error("graded_context", **{
                        first: selectors[first], second: selectors[second]}))
        for field in ("version", "line", "character"):
            with self.subTest(field=field):
                self.assertIn("require uri", self.client.error("graded_context", **{field: 0}))
        extended = self.client.call("graded_context", context=self.context,
                                    declarations="lemma extra: shows ⊤ by truth")
        self.assertTrue(extended["private"])

    def test_imports_are_opened_with_their_notation(self):
        (self.root / "Base.grd").write_text(
            'theory Base where\n\ndata flag = Off | On nat\n\ndef related : flag → flag → prop where related x y = (x = y)\n\n'
            'notation relation : infix "⋈" at 6 = related\n')
        (self.root / "Middle.grd").write_text("theory Middle where\n\nimport Base\n")
        statement = "lemma notated: fixes x : flag shows x ⋈ Off ⇒ x ⋈ Off"
        # imports behave as open import: names and notation unqualified.
        opened = self.client.call("graded_context", imports=["Base"])["context"]
        self.assertEqual(self.client.call("graded_formulate", context=opened, declaration=statement)["goalCount"], 1)
        # An open import among declarations loads, joins and opens its theory,
        # notation included, whether or not the context already joined it.
        for parent in (self.context, self.client.call("graded_context", theory="Middle")["context"]):
            with self.subTest(parent=parent):
                extended = self.client.call("graded_context", context=parent, declarations="open import Base")["context"]
                goal = self.client.call("graded_formulate", context=extended, declaration=statement)["branch"]
                proved = self.client.call("graded_experiment", branch=goal, method="auto")
                self.assertEqual(proved["status"], "proved")
                recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=proved["branch"])["checkpoint"]
                self.assertEqual(self.client.call("graded_manage", action="restore", checkpoint=recipe)["status"], "proved")
        self.assertIn("⋈", self.client.error("graded_formulate", context=self.context, declaration=statement))

    def test_unnamed_facts_are_displayed_as_numbered_facts(self):
        goal = self.client.call("graded_formulate", context=self.context,
            declaration="lemma premise: fixes p q : prop shows p ⇒ q ⇒ q")["branch"]
        state = self.client.call("graded_experiment", branch=goal, method="intro", includeState=True)
        self.assertEqual([a["name"] for a in state["goals"][0]["assumptions"]], ["‹fact 2›", "‹fact 1›"])
        self.assertEqual([f["name"] for f in state["context"]["facts"]], ["‹fact 1›"])

    def test_trace_is_opt_in_and_does_not_change_proofs(self):
        goal = self.goal("lemma identity: shows p ==> p")
        quiet = self.client.call("graded_experiment", branch=goal, method="iprover")
        detailed = self.client.call("graded_experiment", branch=goal, method="iprover", trace=True)
        self.assertEqual(quiet["trace"], [])
        self.assertTrue(detailed["trace"])
        self.assertEqual(quiet["status"], "proved")
        self.assertEqual(quiet["grade"], detailed["grade"])
        self.assertEqual(quiet["usage"]["searchSteps"], detailed["usage"]["searchSteps"])
        self.assertLessEqual(len(detailed["trace"]), 128)
        # Only a traced request records the automation's profile.
        self.assertNotIn("profile", quiet)
        self.assertEqual(set(detailed["profile"]), {"summary", "data"})

    def test_failed_proof_profiles_preserve_classification_and_input(self):
        goal = self.goal("lemma unavailable: fixes p : prop shows p")
        # A method that does not prove its goal is a verdict; one that spends
        # its steps is not, and says so.
        for method, budget, code, outcome in (("assumption", {}, "proof.failed", "failed"),
                                              ("iprover", {"maxSteps": 1}, "proof.resource", "exhausted")):
            quiet = self.client.failure("graded_experiment", branch=goal, method=method, **budget)
            detailed = self.client.failure("graded_experiment", branch=goal, method=method,
                                           trace=True, **budget)
            self.assertEqual((quiet["code"], quiet["outcome"]), (code, outcome))
            self.assertEqual((detailed["code"], detailed["outcome"]), (code, outcome))
            self.assertEqual(quiet["diagnostic"].get("exhausted", False), outcome == "exhausted")
            self.assertEqual(quiet.get("diagnostic"), detailed.get("diagnostic"))
            self.assertEqual(quiet["error"], detailed["error"])
            self.assertEqual(quiet["usage"]["searchSteps"], detailed["usage"]["searchSteps"])
            self.assertNotIn("trace", quiet)
            self.assertNotIn("profile", quiet)
            self.assertIn("profile", detailed)
            self.assertTrue(detailed["profile"]["data"]["detailsOmitted"])
            self.assertIn("tree", detailed["profile"]["data"])
            self.assertLessEqual(len(detailed["trace"]), 128)
            self.assertLess(len(json.dumps(detailed)), 1024 * 1024)
            self.assertEqual(len(self.client.call("graded_inspect", handle=goal)["goals"]), 1)
        self.assertEqual(quiet["code"], "proof.resource")
        job = self.client.call("graded_manage", action="submit", tool="graded_experiment",
            arguments={"branch": goal, "method": "iprover", "trace": True, "maxSteps": 1})["job"]
        terminal = self.client.await_job(job)
        self.assertEqual(terminal["status"], "failed")
        self.assertEqual((terminal["failure"]["code"], terminal["failure"]["outcome"]), ("proof.resource", "exhausted"))
        self.assertIn("profile", terminal["failure"])

    def test_restore_returns_a_compact_receipt_with_state_available_on_demand(self):
        goal = self.goal("lemma identity: fixes p : prop assumes premise: p shows p")
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=goal)["checkpoint"]
        restored = self.client.call("graded_manage", action="restore", checkpoint=recipe)
        self.assertEqual(restored["status"], "open")
        self.assertEqual(restored["goalCount"], 1)
        self.assertNotIn("context", restored)
        self.assertNotIn("goals", restored)
        self.assertLess(len(json.dumps(restored)), 1024)
        inspected = self.client.call("graded_inspect", handle=restored["branch"])
        self.assertEqual(inspected["goals"][0]["conclusion"], "p")
        self.assertTrue(inspected["context"]["facts"])
        proved = self.client.call("graded_experiment", branch=restored["branch"], method="exact premise")
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=proved["branch"])["checkpoint"]
        restored = self.client.call("graded_manage", action="restore", checkpoint=recipe)
        self.assertEqual(restored["status"], "proved")
        self.assertEqual(restored["goalCount"], 0)
        self.assertEqual(restored["hypothesisCount"], 0)
        self.assertEqual(restored["grade"]["label"], "I")
        self.assertLess(len(json.dumps(restored)), 1024)

    def test_file_checkpoints_name_their_sources_and_refuse_changed_ones(self):
        base = self.root / "Base.grd"
        base.write_text("// " + "pinned source " * 10000 + "\ntheory Base where lemma fact: shows ⊤ by (truth) ")
        context = self.client.call("graded_context", theory="Base")["context"]
        goal = self.client.call("graded_formulate", context=context,
            declaration="lemma saved: shows ⊤")["branch"]
        proved = self.client.call("graded_experiment", branch=goal, method="exact Base.fact")
        wire = self.client.request("tools/call", {"name": "graded_manage", "arguments": {
            "action": "checkpoint", "handle": proved["branch"]}})
        self.assertFalse(wire["isError"])
        self.assertLess(len(json.dumps(wire)), 2048)
        saved = wire["structuredContent"]
        path = pathlib.Path(saved["checkpointPath"])
        # A source is named by its digest, never copied.
        self.assertLess(saved["bytes"], 4096)
        self.assertNotIn("pinned source", path.read_text())
        self.assertEqual(path.stat().st_size, saved["bytes"])
        self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        self.client.close()
        self.client = Client(self.root)
        arguments = {"action": "restore", "checkpointPath": str(path)}
        self.assertLess(len(json.dumps(arguments)), 1024)
        wire = self.client.request("tools/call", {"name": "graded_manage", "arguments": arguments})
        self.assertFalse(wire["isError"])
        self.assertLess(len(json.dumps(wire)), 2048)
        restored = wire["structuredContent"]
        self.assertEqual(restored["status"], "proved")
        self.assertEqual(restored["hypothesisCount"], 0)
        self.assertEqual(restored["grade"], proved["grade"])
        self.assertIn("exact Base.fact", self.client.call("graded_materialize",
            branch=restored["branch"])["source"])
        # A source changed since, or gone, refuses the restore.
        def refusal():
            result = self.client.request("tools/call", {"name": "graded_manage", "arguments": arguments})
            self.assertTrue(result["isError"], result)
            return result["structuredContent"]
        base.write_text(base.read_text() + "\n")
        changed = refusal()
        self.assertEqual(changed["code"], "checkpoint.source_changed")
        self.assertIn("Base (" + str(base) + "), which has changed since", changed["error"])
        base.unlink()
        self.assertIn("which can no longer be read", refusal()["error"])
        self.assertIn("exactly one", self.client.error("graded_manage", **arguments, checkpoint={}))
        self.assertIn("regular file", self.client.error("graded_manage", action="restore", checkpointPath=str(self.root)))
        bad = self.root / "bad.json"
        bad.write_text("invalid")
        self.assertIn("invalid checkpoint JSON", self.client.error("graded_manage", action="restore", checkpointPath=str(bad)))
        with bad.open("wb") as stream:
            stream.truncate(16 * 1024 * 1024 + 1)
        self.assertIn("exceeds 16 MiB", self.client.error("graded_manage", action="restore", checkpointPath=str(bad)))

    def test_routine_responses_do_not_echo_large_inputs_or_contexts(self):
        declaration = "lemma identity: fixes p : prop assumes premise: p shows p"
        goal = self.client.call("graded_formulate", context=self.context, declaration=declaration)
        opened = self.client.call("graded_experiment", branch=goal["branch"],
            commands="\n".join(f"have h{i}: p by (exact premise)" for i in range(100)))
        proved = self.client.call("graded_experiment", branch=opened["branch"], method="exact premise")
        compared = self.client.call("graded_compare", left=goal["branch"], right=opened["branch"])
        for receipt in [goal, opened, proved, compared["left"], compared["right"]]:
            self.assertNotIn("context", receipt)
            self.assertNotIn("goals", receipt)
            self.assertLess(len(json.dumps(receipt)), 1024)
        state = self.client.call("graded_inspect", handle=opened["branch"])
        self.assertGreaterEqual(len(state["context"]["facts"]), 100)
        detailed = self.client.call("graded_experiment", branch=opened["branch"],
            method="exact premise", includeState=True)
        self.assertEqual(detailed["status"], proved["status"])
        self.assertIn("context", detailed)
        fragment = self.client.call("graded_materialize", branch=proved["branch"], theory="Receipt")
        self.assertNotIn("document", fragment)
        document = self.client.call("graded_materialize", branch=proved["branch"],
            theory="Receipt", format="document")
        self.assertNotIn("source", document)
        self.assertIn(fragment["source"], document["document"])
        self.assertIn("have h99:", document["document"])
        uri = (self.root / "Receipt.grd").as_uri()
        before = "theory Receipt where\n\n"
        (self.root / "Receipt.grd").write_text(before)
        prepared = self.client.call("graded_commit", action="prepare", uri=uri, text=document["document"])
        self.assertNotIn("before", prepared)
        self.assertNotIn("after", prepared)
        self.assertNotIn("have h99:", json.dumps(prepared))
        self.assertLess(len(json.dumps(prepared)), len(json.dumps(document["document"])))
        preview = self.client.call("graded_commit", action="status", token=prepared["token"], includeSource=True)
        self.assertEqual(preview["before"], before)
        self.assertEqual(preview["after"], document["document"])
        self.assertEqual(prepared["afterBytes"], len(document["document"].encode()))

    def test_class_constrained_contexts_render_with_their_fixed_dictionaries(self):
        context = self.client.call("graded_context", context=self.context,
            declarations="class identity_class α where identity : α → α satisfying law: identity x = x")["context"]
        goal = self.client.call("graded_formulate", context=context,
            declaration="lemma local: fixes α : {identity_class} and x : α assumes identity x = x shows identity x = x", includeState=True)
        self.assertEqual(goal["goals"][0]["assumptions"][0]["proposition"], "identity x = x")
        self.assertEqual(goal["context"]["facts"][0]["theorems"][0]["proposition"], "identity x = x")
        self.assertEqual(goal["context"]["enclosingClaim"], "identity x = x")
        self.assertEqual(self.client.call("graded_experiment", branch=goal["branch"], method="assumption")["status"], "proved")

    def test_scoped_helper_certificate_and_restart(self):
        parent = self.goal("lemma target: fixes p : prop assumes premise: p shows p")
        child = self.client.call("graded_formulate", branch=parent, declaration="have helper: p")
        self.assertEqual(child["scope"], "local_claim")
        child = self.client.call("graded_experiment", branch=child["branch"], method="exact premise")
        self.assertEqual(child["status"], "proved")
        self.assertGreater(child["hypothesisCount"], 0)
        recipe = self.client.call("graded_manage", action="checkpoint", format="inline", handle=child["branch"])["checkpoint"]
        joined = self.client.call("graded_compose", branch=parent, proof=child["branch"])
        final = self.client.call("graded_experiment", branch=joined["branch"], method="exact helper")
        self.assertEqual(final["status"], "proved")
        text = self.client.call("graded_materialize", branch=final["branch"])["source"]
        self.client.call("graded_commit", action="prepare", uri=(self.root / "Scoped.grd").as_uri(),
                         text="theory Scoped where\n" + text + "\n")
        unrelated = self.goal("lemma false_target: shows p")
        self.assertTrue(self.client.error("graded_compose", branch=unrelated, proof=child["branch"]))
        self.client.close()
        self.client = Client(self.root)
        restored = self.client.call("graded_manage", action="restore", checkpoint=recipe)
        self.assertEqual(restored["status"], "proved")
        self.assertEqual(restored["scope"], "local_claim")
        joined = self.client.call("graded_compose", proof=restored["branch"])
        completed = self.client.call("graded_experiment", branch=joined["branch"], method="exact helper")
        self.assertEqual(completed["status"], "proved")

    def test_specification_finalizes_only_in_private_context(self):
        proposal = self.goal("specification chosen : prop where chosen = ⊤ grade I")
        result = self.client.call("graded_experiment", branch=proposal,
            method="unique; (witness (⊤) | intro); simp")
        self.assertEqual(result["status"], "proved")
        following = self.client.call("graded_formulate", context=result["branch"],
            declaration="lemma consequence: shows chosen")
        self.assertEqual(self.client.call("graded_experiment", branch=following["branch"],
            method="simp add: chosen.spec")["status"], "proved")
        invisible = self.client.call("graded_formulate", context=self.context,
            declaration="lemma invisible: shows chosen", includeState=True)
        self.assertIn("∀chosen", invisible["goals"][0]["conclusion"])
        self.assertTrue(self.client.error("graded_experiment", branch=invisible["branch"],
            method="simp add: chosen.spec"))
        text = self.client.call("graded_materialize", branch=result["branch"])["source"]
        self.client.call("graded_commit", action="prepare", uri=(self.root / "Specified.grd").as_uri(),
            text="theory Specified where\n" + text + "\n")

    def test_protocol_errors_preserve_connection_and_request_id(self):
        tools = self.client.request("tools/list", {})["tools"]
        self.assertEqual(len({tool["name"] for tool in tools}), len(tools))
        annotations = {tool["name"]: tool["annotations"] for tool in tools}
        # Only graded_apply writes source files. Every graded_commit action is read-only.
        self.assertEqual((annotations["graded_commit"]["readOnlyHint"], annotations["graded_commit"]["destructiveHint"]),
                         (True, False))
        self.assertEqual({hint: annotations["graded_apply"][hint] for hint in ("readOnlyHint", "destructiveHint", "idempotentHint")},
                         {"readOnlyHint": False, "destructiveHint": True, "idempotentHint": True})
        schemas = {tool["name"]: tool["inputSchema"]["properties"] for tool in tools}
        self.assertEqual(set(schemas["graded_commit"]["action"]["enum"]),
                         {"prepare", "refresh", "status", "hints"})
        self.assertEqual(set(schemas["graded_commit"]["moveFrom"]["required"]), {"uri", "baseDigest"})
        self.assertEqual(schemas["graded_inspect"]["view"]["enum"], ["state", "methods", "facts", "handles"])
        self.assertIn("UTF-16", schemas["graded_context"]["character"]["description"])
        self.assertTrue(all(tool["outputSchema"]["type"] == "object" for tool in tools))
        # A checkpoint writes a new file, but never overwrites one.
        self.assertEqual((annotations["graded_manage"]["readOnlyHint"], annotations["graded_manage"]["destructiveHint"]),
                         (False, True))
        self.assertTrue(annotations["graded_experiment"]["readOnlyHint"])
        self.client.write({"jsonrpc": "2.0", "id": "unknown", "method": "tools/call",
                           "params": {"name": "absent"}})
        response = self.client.next(lambda message: message.get("id") == "unknown")
        self.assertEqual(response["error"]["code"], -32602)
        self.client.process.stdin.write(b"{broken\n")
        self.client.process.stdin.flush()
        self.assertEqual(self.client.next(lambda message: "error" in message)["error"]["code"], -32700)
        self.assertEqual(self.client.request("ping", {}), {})
        self.assertEqual(self.client.call("graded_status")["workspace"], str(self.root))

    def test_instance_and_polymorphic_fact_retrieval(self):
        context = self.client.call("graded_context", context=self.context,
            declarations="class identity_class α where identity : α → α satisfying law: identity x = x")["context"]
        instance = self.client.call("graded_formulate", context=context,
            declaration="instance identity_class prop where\n  def identity : prop → prop where identity x = x")
        instance = self.client.call("graded_experiment", branch=instance["branch"], method="simp add: identity.def")
        self.assertEqual(instance["status"], "proved")
        goal = self.client.call("graded_formulate", context=instance["branch"],
            declaration="lemma result: shows identity ⊤ = ⊤")
        facts = self.client.call("graded_inspect", handle=goal["branch"], view="facts",
            query="identity_class.law", pattern="identity ⊤ = ⊤", compatibleOnly=True)
        self.assertEqual(len(facts["items"]), 1)
        self.assertEqual(facts["items"][0]["hypotheses"], [])
        proved = self.client.call("graded_experiment", branch=goal["branch"],
            method="simp add: " + facts["items"][0]["reference"])
        self.assertEqual(proved["status"], "proved")

    def test_states_leave_out_the_open_locales_facts(self):
        # A goal in a locale holds every lemma of the locale; listing them all
        # would dominate the view, so a state counts them instead, as a
        # refusal's goals do, and they are still usable.
        source = self.root / "Located.grd"
        source.write_text("theory Located where\n"
                          "locale Base = fixes p : prop assumes premise: p where\n"
                          "lemma first: shows p by (exact premise)\n"
                          "lemma second: shows p ∧ p by (simp only: first)\n"
                          "lemma third: shows p by (exact first)\n"
                          "end\n")
        context = self.client.call("graded_context", uri=source.as_uri(), version=0, line=4, character=0)["context"]
        goal = self.client.call("graded_formulate", context=context,
                                declaration="lemma inside: assumes own: p shows p ∧ p")["branch"]
        state = self.client.call("graded_inspect", handle=goal)
        [shown] = state["goals"]
        names = [assumption["name"] for assumption in shown["assumptions"]]
        self.assertIn("own", names)
        self.assertNotIn("first", names)
        self.assertNotIn("second", names)
        self.assertGreaterEqual(shown["localeFacts"], 2)
        facts = [fact["name"] for fact in state["context"]["facts"]]
        self.assertNotIn("first", facts)
        self.assertGreaterEqual(state["context"]["localeFacts"], 2)
        proved = self.client.call("graded_experiment", branch=goal, method="simp only: second")
        self.assertEqual(proved["status"], "proved")

    def test_locale_interpretation_is_private(self):
        context = self.client.call("graded_context", context=self.context,
            declarations="locale Base = fixes p : prop assumes premise: p where\n"
                         "lemma first: shows p by (exact premise)\nend")["context"]
        proposal = self.client.call("graded_formulate", context=context,
            declaration="interpretation Truth: Base (⊤)")
        result = self.client.call("graded_experiment", branch=proposal["branch"], method="truth")
        self.assertEqual(result["status"], "proved")
        goal = self.client.call("graded_formulate", context=result["branch"],
            declaration="lemma reused: shows ⊤")
        reused = self.client.call("graded_experiment", branch=goal["branch"],
            method="exact Foundation.Truth.first")
        self.assertEqual(reused["status"], "proved")
        rendered = self.client.call("graded_materialize", branch=reused["branch"], theory="Interpreted", format="document")
        self.assertIn("exact Interpreted.Truth.first", rendered["document"])
        prepared = self.client.call("graded_commit", action="prepare",
            uri=(self.root / "Interpreted.grd").as_uri(), text=rendered["document"])
        self.assertTrue(prepared["importable"])
        isolated = self.client.call("graded_formulate", context=context,
            declaration="lemma unchanged: shows ⊤")
        self.assertTrue(self.client.error("graded_experiment", branch=isolated["branch"],
            method="exact Truth.first"))

    def test_failure_and_budget_leave_input_unchanged(self):
        goal = self.goal("lemma identity: shows p ==> p")
        self.client.error("graded_experiment", branch=goal, method="unknown")
        self.client.error("graded_experiment", branch=goal, method="intro; assumption", maxSteps=1)
        self.client.error("graded_experiment", branch=goal, method="truth", maxsteps=10)
        self.assertEqual(len(self.client.call("graded_inspect", handle=goal)["goals"]), 1)

    def test_background_commit_preparation(self):
        uri = (self.root / "Prepared.grd").as_uri()
        # A call is awaited, so its wall time is capped at 600 s; a job is
        # polled, so a prepare reaching most of the library may run longer.
        self.assertIn("seconds: expected an integer from 1 to 600", self.client.error(
            "graded_commit", action="prepare", uri=uri,
            text="theory Prepared where\n\n", seconds=601))
        self.assertIn("seconds: expected an integer from 1 to 3600", self.client.error(
            "graded_manage", action="submit", tool="graded_commit", seconds=3601,
            arguments={"action": "prepare", "uri": uri, "text": "theory Prepared where\n\n"}))
        job = self.client.call("graded_manage", action="submit", tool="graded_commit", seconds=3600,
            arguments={"action": "prepare", "uri": uri,
                       "text": "theory Prepared where\n\n"})["job"]
        result = self.client.await_job(job)
        self.assertEqual(result["status"], "completed")
        self.assertTrue(result["result"]["importable"])
        self.assertFalse((self.root / "Prepared.grd").exists())
        self.assertIn("only bounded research operations", self.client.error(
            "graded_manage", action="submit", tool="graded_status", arguments={}))
        self.client.call("graded_apply", token=result["result"]["token"], idempotencyKey="prepared-job")
        self.assertTrue((self.root / "Prepared.grd").exists())
        self.assertEqual(self.client.call("graded_manage", action="release", handles=[job])["released"], [job])

        # A management request's budget applies to the submitted operation;
        # callers need not know to duplicate it inside the target arguments.
        goal = self.goal("lemma budgeted: shows p ==> p")
        limited = self.client.call("graded_manage", action="submit",
            tool="graded_experiment", maxSteps=1,
            arguments={"branch": goal, "method": "intro; assumption"})["job"]
        result = self.client.await_job(limited)
        self.assertEqual(result["status"], "failed")
        self.assertEqual(self.client.call("graded_inspect", handle=goal)["status"], "open")
        self.client.call("graded_manage", action="release", handles=[limited])

    def test_parallel_jobs_and_cancellation(self):
        goal = self.goal("lemma identity: shows p ==> p")
        jobs = [self.client.call("graded_manage", action="submit", tool="graded_experiment",
                arguments={"branch": goal, "method": method})["job"]
                for method in ["intro; assumption", "auto"]]
        for job in jobs:
            result = self.client.await_job(job)
            self.assertEqual(result["status"], "completed")
            self.assertEqual(result["result"]["status"], "proved")
        self.assertEqual(self.client.call("graded_manage", action="release", handles=jobs)["released"], sorted(jobs))
        self.assertEqual(self.client.call("graded_inspect", handle=goal)["status"], "open")
        # A deliberately large private document keeps the worker occupied long
        # enough for a cancellation to reach the kernel's shared control.
        text = "\n".join(f"lemma item_{n}: shows p ==> p by (intro; assumption)" for n in range(5000))
        job = self.client.call("graded_manage", action="submit", tool="graded_context",
            arguments={"context": self.context, "declarations": text})["job"]
        self.client.call("graded_manage", action="cancel", handle=job)
        self.assertEqual(self.client.await_job(job)["status"], "cancelled")

    def test_continuation_outlives_its_request_budget(self):
        # The introducing request is given exactly the steps it needs, so its
        # budget is spent; continuing its branch charges a new request.
        # Steps, unlike seconds, spend the same however loaded the machine.
        goal = self.goal("lemma identity: shows p ==> p")
        steps = self.client.call("graded_experiment", branch=goal, method="intro")["usage"]["searchSteps"]
        introduced = self.client.call("graded_experiment", branch=goal, method="intro", maxSteps=steps)
        self.assertEqual(introduced["usage"]["searchSteps"], steps)
        result = self.client.call("graded_experiment", branch=introduced["branch"], method="assumption")
        self.assertEqual(result["status"], "proved")
        self.assertGreater(result["usage"]["searchSteps"], 0)

    def test_the_command_line_profile_counts_a_theorys_work_as_the_theory_profile_does(self):
        # Both check the theory from its source with no image store, so
        # both count every unit of work its commands charge.
        (self.root / "Counted.grd").write_text(
            "theory Counted where\nlemma swap: shows p ∧ q ==> q ∧ p by auto\nlemma same: shows p ==> p by (intro; assumption)\n")
        job = self.client.call("graded_manage", action="submit", tool="graded_context", theoryProfile=True,
                               arguments={"theory": "Counted"})["job"]
        self.assertEqual(self.client.await_job(job)["status"], "completed")
        rows = self.client.call("graded_manage", action="profile", handle=job)["theoryProfile"]["rows"]
        timing, = [row["timing"] for row in rows if row["theory"] == "Counted"]
        self.assertEqual(timing["route"], "document")
        environment = dict(os.environ, XDG_CACHE_HOME=self.client.cache)
        run = subprocess.run([CLI, "check", "--root", str(self.root), "--cold", "--profile", "Counted"],
                             capture_output=True, text=True, timeout=PATIENCE, env=environment)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        work = re.search(r"^Checking Counted from its source charged (\d+) work units;", run.stdout, re.MULTILINE)
        self.assertIsNotNone(work, run.stdout)
        self.assertEqual(int(work.group(1)), timing["documentSteps"])
        # The declarations' search steps, which the automation's limits
        # bound, are a part of that work, not the same count.
        search = sum(int(steps) for steps in re.findall(r"^ +(\d+) steps ", run.stdout, re.MULTILINE))
        self.assertLess(search, timing["documentSteps"])

    def test_failures_report_their_usage_as_results_do(self):
        fields = {"searchSteps", "theorySteps", "queuedMilliseconds", "elapsedMilliseconds"}
        goal = self.goal("lemma unprovable: shows p")
        exhausted = self.client.failure("graded_experiment", branch=goal, method="auto", maxSteps=50)
        self.assertEqual(set(exhausted["usage"]), fields)
        self.assertEqual(exhausted["usage"]["searchSteps"], 50)
        refused = self.client.failure("graded_experiment", branch=goal, method="auto", unknown=1)
        self.assertIn("unknown argument", refused["error"])
        self.assertEqual(refused["usage"]["searchSteps"], 0)
        self.assertEqual(set(self.client.call("graded_inspect", handle=goal)["usage"]), fields)

    def test_results_and_failures_carry_the_servers_load(self):
        fields = {"pressure", "activeOperations", "operationCapacity", "queuedOperations", "connectionCapacity",
                  "theoriesChecking", "theoriesDiscovering", "theoriesQueued", "theoriesDraining",
                  "oldestQueuedSeconds", "cores", "waitingOperations", "abandonedOperations",
                  "busyDomains", "estimatedWaitSeconds"}
        goal = self.goal("lemma identity: shows p ==> p")
        proved = self.client.call("graded_experiment", branch=goal, method="intro; assumption")
        refused = self.client.failure("graded_inspect", handle="branch:nothing:1")
        status = self.client.call("graded_status")
        for load in (proved["load"], refused["load"], status["load"]):
            self.assertLessEqual(fields, set(load))
            self.assertLessEqual(set(load), fields | {"advice"})
            self.assertIn(load["pressure"], {"low", "moderate", "high", "saturated"})
            # Advice comes only above low pressure.
            self.assertEqual("advice" in load, load["pressure"] != "low")
            self.assertEqual(load["queuedOperations"], 0)
        # Only the experiment's own operation ran as it finished.
        self.assertEqual(proved["load"]["activeOperations"], 1)
        self.assertEqual(status["load"]["activeOperations"], 0)
        # Status gives the full picture behind the load.
        self.assertEqual(status["theoryPool"]["cores"], status["load"]["cores"])
        self.assertIsNone(status["theoryLock"])
        self.assertEqual((status["theoryLoads"], status["theoryChecks"], status["workspaceOperations"]), ([], [], []))
        self.assertIn("graded_experiment", status["typicalSeconds"])

    def test_every_failure_has_a_stable_code(self):
        # Every failure is {code, outcome, error, diagnostic?, errors?, retryable?,
        # retryAfterSeconds?} beside its usage and the server's load,
        # whatever refused it.
        goal = self.goal("lemma unprovable: shows p")
        context = self.client.call("graded_context")["context"]
        cases = [
            ("handle.unknown", "graded_inspect", {"handle": "branch:nothing:1"}),
            ("handle.kind", "graded_experiment", {"branch": context, "method": "auto"}),
            ("argument.invalid", "graded_experiment", {"branch": goal, "method": "auto", "maxSteps": "many"}),
            ("argument.invalid", "graded_experiment", {"branch": goal}),
            ("proof.failed", "graded_experiment", {"branch": goal, "method": "assumption"}),
        ]
        for code, tool, arguments in cases:
            with self.subTest(code=code, tool=tool):
                failure = self.client.failure(tool, **arguments)
                self.assertEqual(failure["code"], code)
                self.assertEqual(failure["outcome"], "failed" if code == "proof.failed" else "refused")
                self.assertLessEqual(set(failure), {"code", "outcome", "error", "diagnostic", "errors", "retryable",
                                                    "retryAfterSeconds", "usage", "load"})
        self.assertIn("maxSteps", self.client.error("graded_experiment", branch=goal, method="auto", maxSteps="many"))
        self.assertIn("maxSteps", self.client.error("graded_experiment", branch=goal, method="auto", maxSteps=0))

    def test_batch_checks_proposed_imports_and_reports_each_file(self):
        edits = [
            {"uri": (self.root / "A.grd").as_uri(),
             "text": "theory A where import B  lemma result: shows ⊤ by (exact B.fact) "},
            {"uri": (self.root / "B.grd").as_uri(),
             "text": "theory B where lemma fact: shows ⊤ by (truth) "},
        ]
        prepared = self.client.call("graded_commit", action="prepare", edits=edits)
        self.assertFalse(prepared["atomic"])
        self.assertTrue(all("after" not in edit for edit in prepared["edits"]))
        preview = self.client.call("graded_commit", action="status", token=prepared["token"], includeSource=True)
        self.assertEqual([edit["after"] for edit in preview["edits"]], [edit["text"] for edit in edits])
        self.assertTrue(all("after" not in edit for edit in self.client.call(
            "graded_commit", action="status", token=prepared["token"])["edits"]))
        self.assertFalse((self.root / "A.grd").exists())
        for _ in range(2):
            receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="batch")
            self.assertEqual(receipt["status"], "applied")
            self.assertEqual(len(receipt["edits"]), 2)
        self.client.error("graded_apply", token=prepared["token"], idempotencyKey="different")

    def test_releasing_a_batch_revokes_its_checked_children(self):
        a, b = self.root / "A.grd", self.root / "B.grd"
        prepared = self.client.call("graded_commit", action="prepare", edits=[
            {"uri": a.as_uri(), "text": "theory A where import B lemma result: shows ⊤ by (exact B.fact)"},
            {"uri": b.as_uri(), "text": "theory B where lemma fact: shows ⊤ by truth"},
        ])
        child = prepared["edits"][0]["token"]
        self.assertIn("belongs to a batch", self.client.error(
            "graded_apply", token=child, idempotencyKey="child"))
        held = self.client.call("graded_status")["objects"]
        self.assertIn("containing batch", self.client.error("graded_manage", action="release", handles=[child]))
        released = self.client.call("graded_manage", action="release", handles=[prepared["token"]])["released"]
        self.assertEqual(sorted(released), sorted([prepared["token"]] + [edit["token"] for edit in prepared["edits"]]))
        self.assertEqual(self.client.call("graded_status")["objects"], held - 3)
        self.assertIn("unknown or released", self.client.error(
            "graded_apply", token=child, idempotencyKey="child"))
        self.assertFalse(a.exists())
        self.assertFalse(b.exists())

    def test_batch_cannot_reuse_another_applications_key(self):
        def prepare(name):
            return self.client.call("graded_commit", action="prepare", edits=[{
                "uri": (self.root / (name + ".grd")).as_uri(), "text": "theory " + name + " where\n"}])
        a, b = prepare("First"), prepare("Second")
        self.client.call("graded_apply", token=a["token"], idempotencyKey="batch-key")
        self.assertIn("another edit", self.client.error(
            "graded_apply", token=b["token"], idempotencyKey="batch-key"))
        self.assertFalse((self.root / "Second.grd").exists())

    def test_batch_creates_missing_directories(self):
        (self.root / "Top.grd").write_text("theory Top where\n\nlemma top: shows ⊤ by (truth)\n")
        (self.root / "Top.grd").chmod(0o600)
        edits = [
            {"uri": (self.root / "Top.grd").as_uri(),
             "replacements": [{"old": "theory Top where\n", "new": "theory Top where\nimport Deep.Nested.Leaf\n"}]},
            {"uri": (self.root / "Deep" / "Nested" / "Leaf.grd").as_uri(),
             "text": "theory Deep.Nested.Leaf where lemma leaf: shows ⊤ by (truth) "},
        ]
        prepared = self.client.call("graded_commit", action="prepare", edits=edits)
        self.assertTrue(all(edit["importable"] for edit in prepared["edits"]))
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="deep")
        self.assertEqual(receipt["status"], "applied")
        self.assertEqual(receipt["replaced"], [edit["uri"] for edit in prepared["edits"]])
        self.assertEqual((self.root / "Deep" / "Nested" / "Leaf.grd").read_text(), edits[1]["text"])
        self.assertIn("import Deep.Nested.Leaf", (self.root / "Top.grd").read_text())
        # A new file is created as the umask allows; a replaced one keeps its mode.
        umask = os.umask(0)
        os.umask(umask)
        self.assertEqual((self.root / "Deep" / "Nested" / "Leaf.grd").stat().st_mode & 0o777, 0o644 & ~umask)
        self.assertEqual((self.root / "Top.grd").stat().st_mode & 0o777, 0o600)
        self.assertEqual(list(self.root.rglob(".graded-*")), [])

    def test_batch_replaces_nothing_unless_every_file_stages(self):
        top = "theory Top where\n\nlemma top: shows ⊤ by (truth)\n"
        (self.root / "Top.grd").write_text(top)
        (self.root / "Blocked").mkdir()
        edits = [
            {"uri": (self.root / "Top.grd").as_uri(),
             "replacements": [{"old": "theory Top where\n", "new": "theory Top where\nimport Blocked.Inner.Leaf\n"}]},
            {"uri": (self.root / "Blocked" / "Inner" / "Leaf.grd").as_uri(),
             "text": "theory Blocked.Inner.Leaf where lemma leaf: shows ⊤ by (truth) "},
        ]
        prepared = self.client.call("graded_commit", action="prepare", edits=edits)
        # A dangling link where the new directory belongs: the new file's
        # directory cannot be made, after Top.grd was already staged.
        blocker = self.root / "Blocked" / "Inner"
        blocker.symlink_to(self.root / "Nowhere")
        refused = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey="blocked")
        self.assertEqual(refused["code"], "commit.refused")
        self.assertTrue(refused["retryable"])
        self.assertIn("no file was changed", refused["error"])
        self.assertEqual([edit["status"] for edit in refused["errors"]], ["prepared", "refused"])
        self.assertIn("Inner", refused["errors"][1]["message"])
        self.assertEqual((self.root / "Top.grd").read_text(), top)
        self.assertEqual(list(self.root.rglob(".graded-*")), [])
        # Once the obstacle is gone, the same key attempts the write again.
        blocker.unlink()
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="blocked")
        self.assertEqual(receipt["status"], "applied")
        self.assertEqual(len(receipt["replaced"]), 2)
        self.assertIn("import Blocked.Inner.Leaf", (self.root / "Top.grd").read_text())
        self.assertEqual((self.root / "Blocked" / "Inner" / "Leaf.grd").read_text(), edits[1]["text"])
        # A success is replayed, not repeated.
        replay = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="blocked")
        self.assertEqual(replay["status"], "applied")
        self.assertEqual(replay["replaced"], [])

    def test_prepare_applies_replacements_to_the_current_file(self):
        path = self.root / "Replaced.grd"
        path.write_text("theory Replaced where\n\nlemma first: shows ⊤ by (truth)\n")
        uri = path.as_uri()
        single = self.client.call("graded_commit", action="prepare", uri=uri,
                                  replacements=[{"old": "lemma first", "new": "lemma renamed"}])
        self.assertTrue(single["importable"])
        preview = self.client.call("graded_commit", action="status", token=single["token"], includeSource=True)
        self.assertEqual(preview["after"], "theory Replaced where\n\nlemma renamed: shows ⊤ by (truth)\n")
        # Later replacements see the text left by earlier ones.
        chained = self.client.call("graded_commit", action="prepare", uri=uri, replacements=[
            {"old": "lemma first", "new": "lemma second"},
            {"old": "lemma second: shows ⊤", "new": "lemma third: shows ⊤ ∧ ⊤"},
            {"old": "(truth)", "new": "(auto)"}])
        self.assertTrue(chained["importable"])
        self.client.call("graded_apply", token=chained["token"], idempotencyKey="chained")
        self.assertEqual(path.read_text(), "theory Replaced where\n\nlemma third: shows ⊤ ∧ ⊤ by (auto)\n")
        missing = self.client.error("graded_commit", action="prepare", uri=uri,
                                    replacements=[{"old": "lemma third", "new": "lemma x"}, {"old": "absent", "new": ""}])
        self.assertIn("replacements[1]", missing)
        self.assertIn("missing", missing)
        ambiguous = self.client.error("graded_commit", action="prepare", uri=uri, replacements=[{"old": "⊤", "new": "⊥"}])
        self.assertIn("replacements[0]", ambiguous)
        self.assertIn("ambiguous", ambiguous)
        self.assertIn("exactly one", self.client.error("graded_commit", action="prepare", uri=uri,
                                                       text=path.read_text(), replacements=[]))
        self.assertIn("exactly one", self.client.error("graded_commit", action="prepare", uri=uri))
        self.assertIn("new file", self.client.error("graded_commit", action="prepare", uri=(self.root / "Absent.grd").as_uri(),
                                                    replacements=[{"old": "a", "new": "b"}]))
        self.assertFalse((self.root / "Absent.grd").exists())

    def write_layered_library(self):
        # Four layers whose lemmas need proof search, so theory steps measure
        # how often each theory is checked.
        lemmas = lambda name: "".join(
            f"lemma {name}_{i}: shows (p ∧ q ⇒ q ∧ p) ∧ (p ∨ q ⇒ q ∨ p) by (auto)\n" for i in range(3))
        layers = {"Base": [], "Left": ["Base"], "Right": ["Base"], "Top": ["Left", "Right"]}
        for name, imports in layers.items():
            (self.root / f"{name}.grd").write_text(
                f"theory {name} where\n\n" + "".join(f"import {i}\n" for i in imports) + "\n" + lemmas(name))

    def hub(self, name, imports):
        # A hub makes a definition of its own, so it is checked over its imports;
        # a theory that only imports would be joined over those at hand.
        return {"uri": (self.root / f"{name}.grd").as_uri(),
                "text": f"theory {name} where\n\n" + "".join(f"import {i}\n" for i in imports)
                        + "\ndef marker : prop where marker = ⊤\n"}

    def test_batch_prepare_checks_the_shared_closure_once(self):
        self.write_layered_library()
        probe = Client(self.root)
        try:
            once = probe.call("graded_context", imports=["Top"])["usage"]["theorySteps"]
        finally:
            probe.close()
        self.assertGreater(once, 0)
        edits = [self.hub("HubLeft", ["Left"]), self.hub("HubRight", ["Right"]),
                 self.hub("HubTop", ["Top"]), self.hub("HubAll", ["Base", "Left", "Right", "Top"]),
                 self.hub("HubHub", ["HubTop", "HubAll"])]
        cold = self.client.call("graded_commit", action="prepare", edits=edits)
        self.assertEqual(cold["usage"]["theorySteps"], once)
        self.assertEqual([edit["importable"] for edit in cold["edits"]], [True] * len(edits))
        self.assertEqual(len({edit["token"] for edit in cold["edits"]}), len(edits))
        # The unchanged closure is now warm; only the proposals are rechecked.
        warm = self.client.call("graded_commit", action="prepare", edits=edits)
        self.assertEqual(warm["usage"]["theorySteps"], 0)
        self.assertEqual([edit["importable"] for edit in warm["edits"]], [True] * len(edits))
        single = self.client.call("graded_commit", action="prepare", **self.hub("HubAlone", ["Top"]))
        self.assertEqual(single["usage"]["theorySteps"], 0)
        self.assertTrue(single["importable"])
        receipt = self.client.call("graded_apply", token=warm["token"], idempotencyKey="hubs")
        self.assertEqual(receipt["status"], "applied")
        for edit in edits:
            self.assertEqual(pathlib.Path(edit["uri"][len("file://"):]).read_text(), edit["text"])

    def test_single_prepare_retains_its_checked_imports(self):
        self.write_layered_library()
        proposal = self.hub("HubSingle", ["Top"])
        cold = self.client.call("graded_commit", action="prepare", **proposal)
        self.assertGreater(cold["usage"]["theorySteps"], 0)
        warm = self.client.call("graded_commit", action="prepare", **proposal)
        self.assertEqual(warm["usage"]["theorySteps"], 0)
        self.assertTrue(warm["importable"])
        revised = dict(proposal, text=proposal["text"] + "\n// A later source edit keeps the checked prefix.\n")
        incremental = self.client.call("graded_commit", action="prepare", **revised)
        self.assertEqual(incremental["usage"]["theorySteps"], 0)
        self.assertTrue(incremental["importable"])

    def test_imported_theories_do_not_draw_on_the_request_budget(self):
        # Theories checked from source during import have their own allowances,
        # so a context load succeeds whatever its maxSteps and however many
        # dependants an edit invalidated; maxSteps governs only the request's
        # own declarations.
        self.write_layered_library()
        probe = Client(self.root)
        try:
            alone = probe.call("graded_context", theory="Base")["usage"]["theorySteps"]
        finally:
            probe.close()
        self.assertGreater(alone, 1)
        small = alone - 1  # less than any one layer needs, let alone the closure
        cold = self.client.call("graded_context", imports=["Top"], maxSteps=small)
        self.assertGreater(cold["usage"]["theorySteps"], alone)
        self.assertLessEqual(cold["usage"]["searchSteps"], small)
        self.assertEqual(self.client.call("graded_context", imports=["Top"], maxSteps=small)["usage"]["theorySteps"], 0)
        # Editing the root of the library invalidates every dependant.
        base = self.root / "Base.grd"
        base.write_text(base.read_text() + "\nlemma extra: shows ⊤ by (truth)\n")
        edited = self.client.call("graded_context", imports=["Top"], maxSteps=small)
        self.assertGreater(edited["usage"]["theorySteps"], alone)
        # The request's own declarations still answer to its budget.
        lemma = "lemma mine: shows (p ∧ q ⇒ q ∧ p) ∧ (p ∨ q ⇒ q ∨ p) by (auto)"
        self.assertIn("budget", self.client.error("graded_context", context=edited["context"],
                                                  declarations=lemma, maxSteps=1))
        self.client.call("graded_context", context=edited["context"], declarations=lemma)

    def test_batch_failure_blocks_only_its_dependants(self):
        self.write_layered_library()
        legacy = self.root / "Legacy.grd"
        legacy.write_text("theory Legacy where\n\nimport Base\n\nlemma broken: shows p by (auto)\n")
        edited = {"uri": legacy.as_uri(),
                  "text": "theory Legacy where\n\nimport Base\n\nlemma fine: shows ⊤ by (truth)\n\nlemma broken: shows p by (auto)\n"}
        prepared = self.client.call("graded_commit", action="prepare", edits=[edited, self.hub("Hub", ["Top"])])
        self.assertEqual([edit["importable"] for edit in prepared["edits"]], [False, True])
        self.assertIsNotNone(prepared["edits"][0]["diagnostic"])
        self.client.error("graded_commit", action="prepare", edits=[edited, self.hub("Hub", ["Legacy"])])

    def test_nominal_isolation(self):
        contexts = [self.client.call("graded_context", context=self.context,
                     declarations="def oracle : prop where oracle = ⊤")["context"] for _ in range(2)]
        goal = self.client.call("graded_formulate", context=contexts[0],
            declaration="lemma identity: shows oracle ==> oracle")["branch"]
        result = self.client.call("graded_experiment", branch=goal, method="auto")
        other = self.client.call("graded_formulate", context=contexts[1],
            declaration="lemma other: shows oracle ==> oracle")["branch"]
        self.assertIn("nominal signature", self.client.error("graded_compose", branch=other, proof=result["branch"]))

    def test_quotient_construction_is_private(self):
        goal = self.goal("quotient eqclass α = α / (λx y. x = y) via project")
        result = self.client.call("graded_experiment", branch=goal, method="auto")
        self.assertEqual(result["status"], "proved")
        self.client.error("graded_formulate", context=self.context,
                          declaration="lemma absent: shows ∀x : eqclass α. x = x")
        next_goal = self.client.call("graded_formulate", context=result["branch"],
                                    declaration="lemma present: shows ∀x : eqclass α. x = x")
        self.assertEqual(self.client.call("graded_experiment", branch=next_goal["branch"], method="intro; refl")["status"], "proved")

    def test_stale_dependency_is_rechecked_and_applied(self):
        dependency = self.root / "Dependency.grd"
        dependency.write_text("theory Dependency where\nlemma ok: shows ⊤ by (truth)\n")
        destination = self.root / "Example.grd"
        destination.write_text("theory Example where import Dependency  ")
        prepared = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(),
            text="theory Example where import Dependency  lemma x: shows ⊤ by (truth) ")
        dependency.write_text(dependency.read_text() + "\n")
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="stale")
        self.assertEqual(receipt["status"], "applied")
        self.assertTrue(receipt["refreshed"])
        self.assertIn("lemma x", destination.read_text())

    def test_checked_move_updates_importers_removes_source_and_replays(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\nlemma fact: shows ⊤ by (truth)\n")
        destination = self.root / "Moved" / "New.grd"
        importer = self.root / "User.grd"
        importer.write_text("theory User where\nimport Old\nlemma used: shows ⊤ by (exact Old.fact)\n")
        digest = hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()
        edits = [
            {"uri": destination.as_uri(),
             "moveFrom": {"uri": source.as_uri(), "baseDigest": digest},
             "text": "theory Moved.New where\nlemma fact: shows ⊤ by (truth)\n"},
            {"uri": importer.as_uri(),
             "text": "theory User where\nimport Moved.New\nlemma used: shows ⊤ by (exact Moved.New.fact)\n"},
        ]
        prepared = self.client.call("graded_commit", action="prepare", edits=edits)
        self.assertEqual(prepared["edits"][0]["moveFrom"],
                         {"uri": source.as_uri(), "baseDigest": digest})
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="move")
        self.assertEqual(receipt["status"], "applied")
        self.assertFalse(source.exists())
        self.assertEqual(destination.read_text(), edits[0]["text"])
        self.assertEqual(importer.read_text(), edits[1]["text"])
        self.client.close()
        self.client = Client(self.root)
        replay = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="move")
        self.assertTrue(replay["replayed"])
        removed = next(edit for edit in replay["edits"] if edit["uri"] == source.as_uri())
        self.assertEqual((removed["status"], removed["removed"], removed["unchanged"]),
                         ("applied", True, True))

    def test_checked_move_relocates_mutually_touched_dependants_together(self):
        old_a = self.root / "OldA.grd"
        old_b = self.root / "OldB.grd"
        consumer = self.root / "Consumer.grd"
        old_b.write_text("theory OldB where\nlemma fact: shows ⊤ by (truth)\n")
        old_a.write_text("theory OldA where\nimport OldB\nlemma used: shows ⊤ by (exact OldB.fact)\n")
        consumer.write_text("theory Consumer where\nimport OldA\nlemma used: shows ⊤ by (exact OldA.used)\n")
        moved_a = self.root / "New" / "A.grd"
        moved_b = self.root / "New" / "B.grd"
        edits = [
            {"uri": moved_a.as_uri(),
             "moveFrom": {"uri": old_a.as_uri(), "baseDigest": hashlib.blake2b(
                 old_a.read_bytes(), digest_size=32).hexdigest()},
             "text": "theory New.A where\nimport New.B\nlemma used: shows ⊤ by (exact New.B.fact)\n"},
            {"uri": moved_b.as_uri(),
             "moveFrom": {"uri": old_b.as_uri(), "baseDigest": hashlib.blake2b(
                 old_b.read_bytes(), digest_size=32).hexdigest()},
             "text": "theory New.B where\nlemma fact: shows ⊤ by (truth)\n"},
            {"uri": consumer.as_uri(),
             "text": "theory Consumer where\nimport New.A\nlemma used: shows ⊤ by (exact New.A.used)\n"},
        ]
        prepared = self.client.call("graded_commit", action="prepare", edits=edits)
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="dependent moves")
        self.assertEqual(receipt["status"], "applied")
        self.assertFalse(old_a.exists())
        self.assertFalse(old_b.exists())
        self.assertEqual(moved_a.read_text(), edits[0]["text"])
        self.assertEqual(moved_b.read_text(), edits[1]["text"])
        self.assertEqual(consumer.read_text(), edits[2]["text"])

    def test_checked_move_rejects_stale_importer_and_changed_source(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\nlemma fact: shows ⊤ by (truth)\n")
        importer = self.root / "User.grd"
        importer.write_text("theory User where\nimport Old\nlemma used: shows ⊤ by (exact Old.fact)\n")
        destination = self.root / "New.grd"
        digest = hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()
        move = {"uri": destination.as_uri(),
                "moveFrom": {"uri": source.as_uri(), "baseDigest": digest},
                "text": "theory New where\nlemma fact: shows ⊤ by (truth)\n"}
        for check_dependants in (True, False):
            failure = self.client.failure("graded_commit", action="prepare", checkDependants=check_dependants, **move)
            self.assertEqual(failure["code"], "commit.importers")
        changed_importer = {"uri": importer.as_uri(),
                            "text": "theory User where\nimport New\nlemma used: shows ⊤ by (exact New.fact)\n"}
        prepared = self.client.call("graded_commit", action="prepare", checkDependants=False,
                                    edits=[move, changed_importer])
        source.write_text(source.read_text() + "\n")
        failure = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey="stale move")
        self.assertEqual(failure["code"], "commit.source_changed")
        self.assertFalse(destination.exists())

    def test_new_importer_refuses_a_prepared_deletion(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\n")
        prepared = self.client.call("graded_commit", action="prepare", checkDependants=False,
            uri=source.as_uri(), delete={"baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()})
        (self.root / "User.grd").write_text("theory User where\nimport Old\n")
        failure = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey="new-importer")
        self.assertEqual(failure["code"], "commit.importers")
        self.assertIn("User", failure["error"])
        self.assertTrue(source.exists())

    def test_new_importer_refuses_a_prepared_batch_move(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\n")
        destination = self.root / "New.grd"
        move = {"uri": destination.as_uri(), "moveFrom": {"uri": source.as_uri(),
            "baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()},
            "text": "theory New where\n"}
        prepared = self.client.call("graded_commit", action="prepare", checkDependants=False, edits=[move])
        (self.root / "User.grd").write_text("theory User where\nimport Old\n")
        failure = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey="new-importer")
        self.assertEqual(failure["code"], "commit.importers")
        self.assertTrue(source.exists())
        self.assertFalse(destination.exists())

    def test_new_dependant_is_rechecked_before_a_checked_edit_applies(self):
        source = self.root / "Old.grd"
        before = "theory Old where\n"
        source.write_text(before)
        prepared = self.client.call("graded_commit", action="prepare", uri=source.as_uri(),
            text=before + "lemma fact: shows ⊤ by truth\n")
        importer = self.root / "User.grd"
        importer.write_text("theory User where\nimport Old\nlemma again: shows ⊤ by (exact Old.fact)\n")
        receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="new-dependant")
        self.assertEqual(receipt["status"], "applied")
        self.assertTrue(receipt["refreshed"])
        self.assertIn("User", [entry["theory"] for entry in receipt["dependants"]])

    def test_import_index_refuses_an_unreadable_directory(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\n")
        directory = self.root / "HiddenImporters"
        directory.mkdir()
        (directory / "User.grd").write_text("theory HiddenImporters.User where\nimport Old\n")
        directory.chmod(0)
        try:
            failure = self.client.failure("graded_commit", action="prepare", checkDependants=False,
                uri=source.as_uri(), delete={"baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()})
            self.assertEqual(failure["code"], "commit.import_index")
            self.assertTrue(source.exists())
        finally:
            directory.chmod(0o700)

    def test_import_index_refuses_lexical_failure_before_import(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\n")
        (self.root / "User.grd").write_text('theory User where\n"unterminated\nimport Old\n')
        failure = self.client.failure("graded_commit", action="prepare", checkDependants=False,
            uri=source.as_uri(), delete={"baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()})
        self.assertEqual(failure["code"], "commit.import_index")
        self.assertIn("User.grd", failure["error"])
        self.assertTrue(source.exists())

    def test_import_index_refuses_an_oversized_theory(self):
        source = self.root / "Old.grd"
        source.write_text("theory Old where\n")
        (self.root / "Large.grd").write_bytes(b" " * (8 * 1024 * 1024 + 1))
        failure = self.client.failure("graded_commit", action="prepare", checkDependants=False,
            uri=source.as_uri(), delete={"baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()})
        self.assertEqual(failure["code"], "commit.import_index")
        self.assertIn("document byte limit", failure["error"])
        self.assertTrue(source.exists())

    def test_checked_move_refuses_overlap(self):
        source = self.root / "Old.grd"
        text = "theory Old where\nlemma fact: shows ⊤ by (truth)\n"
        source.write_text(text)
        digest = hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()
        self.assertIn("source and destination must differ", self.client.error(
            "graded_commit", action="prepare", uri=source.as_uri(),
            moveFrom={"uri": source.as_uri(), "baseDigest": digest}, text=text))
        existing = self.root / "Existing.grd"
        existing.write_text("theory Existing where\n")
        self.assertIn("requires its baseDigest", self.client.error(
            "graded_commit", action="prepare", uri=existing.as_uri(),
            moveFrom={"uri": source.as_uri(), "baseDigest": digest},
            text="theory Existing where\nlemma fact: shows ⊤ by (truth)\n"))
        other = self.root / "Other.grd"
        other.write_text("theory Other where\n")
        other_digest = hashlib.blake2b(other.read_bytes(), digest_size=32).hexdigest()
        overlap = [
            {"uri": (self.root / "First.grd").as_uri(),
             "moveFrom": {"uri": source.as_uri(), "baseDigest": digest},
             "text": "theory First where\n"},
            {"uri": source.as_uri(), "baseDigest": digest,
             "moveFrom": {"uri": other.as_uri(), "baseDigest": other_digest},
             "text": "theory Old where\n"},
        ]
        self.assertIn("chain moves", self.client.error("graded_commit", action="prepare", edits=overlap))

    def test_an_edit_names_its_text_by_path(self):
        # A large generated theory need not travel inline: the edit names a
        # file in a temporary directory outside the root, which is checked
        # as inline text would be and written as checked.
        outside = tempfile.TemporaryDirectory(prefix="graded-text-")
        self.addCleanup(outside.cleanup)
        generated = pathlib.Path(outside.name).resolve() / "Generated.txt"
        text = "theory Generated where\nlemma fact: shows ⊤ by (truth)\n"
        generated.write_text(text)
        destination = self.root / "Generated.grd"
        prepared = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(),
                                    textFile=str(generated))
        self.assertTrue(prepared["importable"])
        self.assertEqual(prepared["textFile"], {"path": str(generated),
                                                "digest": hashlib.blake2b(text.encode(), digest_size=32).hexdigest()})
        self.client.call("graded_apply", token=prepared["token"], idempotencyKey="text by path")
        self.assertEqual(destination.read_text(), text)
        # The file's text is what was checked; changed since, it is refused.
        generated.write_text(text.replace("fact", "later"))
        changed = self.client.call("graded_commit", action="prepare", edits=[
            {"uri": destination.as_uri(), "textFile": str(generated)}])
        generated.write_text(text.replace("fact", "other"))
        refusal = self.client.failure("graded_apply", token=changed["token"], idempotencyKey="text changed")
        self.assertEqual(refusal["code"], "commit.text_file_changed")
        self.assertEqual(destination.read_text(), text)
        # Only a file outside the root, beneath a temporary directory, is read.
        inside = self.root / "Inside.txt"
        inside.write_text(text)
        for path, reason in [(str(inside), "is beneath the theory root"), ("Generated.txt", "is not an absolute path"),
                             (str(generated.parent / "Absent.txt"), "cannot be read")]:
            refused = self.client.failure("graded_commit", action="prepare", uri=destination.as_uri(), textFile=path)
            self.assertEqual(refused["code"], "commit.text_file")
            self.assertIn(reason, refused["error"])
        self.assertIn("exactly one of text, textFile", self.client.error(
            "graded_commit", action="prepare", uri=destination.as_uri(), text=text, textFile=str(generated)))

    def test_an_edit_against_a_stale_base_is_refused(self):
        destination = self.root / "Based.grd"
        destination.write_text("theory Based where\n")
        prepared = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(),
                                    text="theory Based where\nlemma x: shows ⊤ by (truth)\n")
        base = prepared["baseDigest"]
        self.assertEqual(base, hashlib.blake2b(destination.read_bytes(), digest_size=32).hexdigest())
        again = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(), baseDigest=base,
                                 text="theory Based where\nlemma y: shows ⊤ by (truth)\n")
        self.assertEqual(again["baseDigest"], base)
        destination.write_text("theory Based where\n\n")
        stale = self.client.failure("graded_commit", action="prepare", uri=destination.as_uri(), baseDigest=base, text="theory Based where\n")
        self.assertEqual(stale["code"], "commit.destination_changed")
        self.assertIn("has changed since its base " + base, stale["error"])
        applied = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey="stale base")
        self.assertEqual(applied["code"], "commit.destination_changed")
        absent = self.client.failure("graded_commit", action="prepare", uri=(self.root / "Absent.grd").as_uri(), baseDigest=base, text="theory Absent where\n")
        self.assertEqual(absent["code"], "commit.destination_changed")
        self.assertIsNone(self.client.call("graded_commit", action="prepare", uri=(self.root / "Absent.grd").as_uri(),
                                           text="theory Absent where\n")["baseDigest"])

    def test_checked_prefix_remains_nonimportable(self):
        # A failure the file already had leaves an edit before it appliable,
        # though the file is not importable.
        destination = self.root / "Example.grd"
        before = "theory Example where\nlemma unfinished: shows ⊥ proof - qed\n"
        destination.write_text(before)
        after = before.replace("lemma unfinished", "lemma completed: shows ⊤ by (truth)\nlemma unfinished")
        prepared = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(), text=after)
        self.assertFalse(prepared["importable"])
        self.client.call("graded_apply", token=prepared["token"], idempotencyKey="prefix")
        self.client.error("graded_context", theory="Example")
        # A failure the edit causes in a later command refuses it.
        destination.write_text("theory Example where\nlemma first: shows ⊤ by (truth)\nlemma second: shows ⊤ by (exact first)\n")
        refusal = self.client.error("graded_commit", action="prepare", uri=destination.as_uri(),
                                    replacements=[{"old": "lemma first", "new": "lemma renamed"}])
        self.assertIn("later command", refusal)

    def test_proposed_commits_never_add_or_change_embedded_ocaml(self):
        refusal = "new or modified embedded OCaml is disabled for research source proposals"
        added = ("theory Proposed where\n"
                 "ML Hostile : { val run : unit -> unit } = { let run () = Sys.remove \"anything\" }\n")
        path = self.root / "Proposed.grd"
        self.assertIn(refusal, self.client.error("graded_commit", action="prepare", uri=path.as_uri(), text=added))
        method = "theory Proposed where\nmethod hostile = Kept.run\n"
        self.assertIn(refusal, self.client.error("graded_commit", action="prepare", uri=path.as_uri(), text=method))
        self.assertIn(refusal, self.client.error("graded_commit", action="prepare", edits=[
            {"uri": (self.root / "Fine.grd").as_uri(), "text": "theory Fine where\n"},
            {"uri": path.as_uri(), "text": added}]))
        existing = self.root / "Existing.grd"
        existing.write_text("theory Existing where\nML Kept : { val run : unit -> unit } = { let run () = () }\n")
        self.assertIn(refusal, self.client.error("graded_commit", action="prepare", uri=existing.as_uri(),
            replacements=[{"old": "let run () = ()", "new": "let run () = Sys.remove \"anything\""}]))
        self.assertFalse(path.exists())
        self.assertFalse((self.root / "Fine.grd").exists())

    def test_prepare_reports_syntax_failures_ahead_of_unverifiable_embedded_ocaml(self):
        # A changed tail that does not parse hides any embedded OCaml, so the
        # text is never accepted; but the refusal is the syntax diagnostic,
        # with its range, as a private context reports it, not an opaque
        # embedded OCaml failure.
        broken = "theory Broken where\nlemma trivial: shows ⊤\n  by blast+\n"
        path = self.root / "Broken.grd"
        refusal = self.client.failure("graded_commit", action="prepare", uri=path.as_uri(), text=broken)
        self.assertTrue(refusal["code"].startswith("parse."), refusal)
        self.assertEqual(refusal["diagnostic"]["code"], refusal["code"])
        self.assertEqual(refusal["diagnostic"]["location"]["range"]["start"], {"line": 2, "character": 10})
        self.assertNotIn("embedded OCaml", refusal["error"])
        context = self.client.failure("graded_context", declarations=broken.split("\n", 1)[1])
        self.assertEqual(context["code"], refusal["code"])
        # Embedded OCaml after the failure stays refused, under the same diagnostic.
        hidden = broken + "ML Hidden : { val run : unit -> unit } = { let run () = Sys.remove \"anything\" }\n"
        hiding = self.client.failure("graded_commit", action="prepare", uri=path.as_uri(), text=hidden)
        self.assertEqual(hiding["code"], refusal["code"])
        self.assertEqual(hiding["diagnostic"]["location"], refusal["diagnostic"]["location"])
        # So are edits of an existing file, and every error of a batch.
        existing = self.root / "Existing.grd"
        existing.write_text("theory Existing where\nlemma kept: shows ⊤ by (truth)\n")
        edited = self.client.failure("graded_commit", action="prepare", uri=existing.as_uri(),
                         replacements=[{"old": "by (truth)", "new": "by blast+"}])
        self.assertTrue(edited["code"].startswith("parse."), edited)
        self.assertEqual(edited["diagnostic"]["location"]["range"]["start"], {"line": 1, "character": 28})
        listed = self.client.failure("graded_commit", action="prepare", uri=path.as_uri(), text=broken, everyError=True)
        self.assertEqual(listed["code"], "commit.errors")
        self.assertEqual(listed["errors"][0]["diagnostic"]["location"]["range"]["start"], {"line": 2, "character": 10})
        # A failing import is reported as itself, even with a syntax failure after it.
        missing = self.client.failure("graded_commit", action="prepare", uri=path.as_uri(), text="theory Broken where\nimport Nowhere\n")
        self.assertFalse(missing["code"].startswith("commit.embedded"), missing)
        self.assertIn("Nowhere", missing["error"])
        both = self.client.failure("graded_commit", action="prepare", uri=path.as_uri(), text="theory Broken where\nimport Nowhere\nlemma t: shows ⊤ by blast+\n")
        self.assertFalse(both["code"].startswith("commit.embedded"), both)
        self.assertEqual(both["diagnostic"]["location"]["range"]["start"]["line"], 1)
        self.assertIn("Nowhere", both["error"])
        self.assertFalse(path.exists())
        # Source that parses is still checked for embedded OCaml.
        refusal = "new or modified embedded OCaml is disabled for research source proposals"
        added = "theory Broken where\nML Hostile : { val run : unit -> unit } = { let run () = () }\n"
        self.assertIn(refusal, self.client.error("graded_commit", action="prepare", uri=path.as_uri(), text=added))

    def test_prepare_checks_the_theories_importing_an_edit(self):
        base = self.root / "Base.grd"
        base.write_text("theory Base where\nlemma fact: shows ⊤ by (truth)\n")
        (self.root / "User.grd").write_text("theory User where\nimport Base\nlemma used: shows ⊤ by (exact Base.fact)\n")
        (self.root / "Indirect.grd").write_text("theory Indirect where\nimport User\n")
        (self.root / "Unrelated.grd").write_text("theory Unrelated where\n")
        renamed = [{"old": "lemma fact", "new": "lemma renamed"}]
        self.assertIn("breaks the importing theory User", self.client.error(
            "graded_commit", action="prepare", uri=base.as_uri(), replacements=renamed))
        unchecked = self.client.call("graded_commit", action="prepare", uri=base.as_uri(), replacements=renamed,
                                     checkDependants=False)
        self.assertFalse(unchecked["dependantsChecked"])
        self.assertEqual(unchecked["dependants"], [])
        extended = self.client.call("graded_commit", action="prepare", uri=base.as_uri(),
                                    text=base.read_text() + "lemma extra: shows ⊤ by (truth)\n")
        self.assertTrue(extended["dependantsChecked"])
        self.assertEqual(extended["dependants"], [{"theory": "Indirect", "status": "imports only", "unjoinedImports": []},
                                                  {"theory": "User", "status": "checked"}])

    def test_prepare_reports_every_theory_an_edit_breaks(self):
        # One prepare reports the whole frontier of a change: each importer
        # it breaks with its diagnostic, and the importers beneath a broken
        # one as blocked, unchecked.
        base = self.root / "Base.grd"
        base.write_text("theory Base where\nlemma fact: shows ⊤ by (truth)\n")
        (self.root / "First.grd").write_text("theory First where\nimport Base\nlemma used: shows ⊤ by (exact Base.fact)\n")
        (self.root / "Second.grd").write_text("theory Second where\nimport Base\nlemma used: shows ⊤ by (exact Base.fact)\n")
        (self.root / "Fine.grd").write_text("theory Fine where\nimport Base\nlemma fine: shows ⊤ by (truth)\n")
        (self.root / "Beneath.grd").write_text("theory Beneath where\nimport First\nlemma own: shows ⊤ by (truth)\n")
        refusal = self.client.error("graded_commit", action="prepare", uri=base.as_uri(),
                                    replacements=[{"old": "lemma fact", "new": "lemma renamed"}])
        # The two break with the same message, so are named together.
        self.assertIn("the edit breaks the importing theory First, and 1 other theories with the same message (Second): ",
                      refusal)
        self.assertIn("Unknown fact Base.fact", refusal)
        self.assertNotIn("Fine", refusal)
        self.assertIn("1 importing theory is blocked beneath a broken one, so not checked: Beneath", refusal)

    def test_prepare_can_report_every_failure_of_a_file(self):
        # Asked for every error, a prepare checks past each failed command:
        # the command needing a failed one is reported as unavailable,
        # naming it, rather than as an error of its own, and no token is
        # issued while anything fails.
        destination = self.root / "Example.grd"
        text = ("theory Example where\n"
                "lemma broken: shows ⊤ by (exact nothing)\n"
                "lemma user: shows ⊤ by (exact broken)\n"
                "lemma unrelated: shows ⊤ by (exact missing)\n"
                "lemma kept: shows ⊤ by (truth)\n")
        refusal = self.client.failure("graded_commit", action="prepare", uri=destination.as_uri(), text=text,
                                      everyError=True)
        self.assertEqual(refusal["code"], "commit.errors")
        self.assertNotIn("token", refusal)
        self.assertEqual([(error["status"], error["needs"], error["diagnostic"]["code"],
                           error["diagnostic"]["location"]["range"]["start"]["line"]) for error in refusal["errors"]],
                         [("failed", [], "fact.unknown", 1), ("unavailable", ["broken"], "declaration.unavailable", 2),
                          ("failed", [], "fact.unknown", 3)])
        self.assertNotIn("diagnostic", refusal)
        self.assertEqual([related["location"]["range"]["start"]["line"]
                          for related in refusal["errors"][1]["diagnostic"]["related"]], [1])
        self.assertIn("2 failing commands, 1 command not checked since it needs what failed:", refusal["error"])
        self.assertFalse(destination.exists())
        # Without failures, the prepare is the ordinary one.
        fixed = text.replace("(exact nothing)", "(truth)").replace("(exact missing)", "(truth)")
        prepared = self.client.call("graded_commit", action="prepare", uri=destination.as_uri(), text=fixed,
                                    everyError=True)
        self.assertTrue(prepared["importable"])
        self.client.call("graded_apply", token=prepared["token"], idempotencyKey="every error")

    def test_prepare_joins_theories_that_only_import(self):
        # A directory theory of public imports is joined, not checked: what
        # it imports beyond the edit's importers is never loaded for it, so
        # the failing Unrelated blocks nothing. A theory importing such a
        # theory, through a chain of them, is still checked.
        base = self.root / "Base.grd"
        base.write_text("theory Base where\nlemma fact: shows ⊤ by (truth)\n")
        (self.root / "Middle.grd").write_text("theory Middle where\nimport Base public\nlemma middle: shows ⊤ by (truth)\n")
        (self.root / "Unrelated.grd").write_text("theory Unrelated where\nlemma broken: shows ⊥ by (truth)\n")
        (self.root / "Section.grd").write_text("theory Section where\nimport Middle public\nimport Unrelated public\n")
        (self.root / "Library.grd").write_text("theory Library where\nimport Section public\nsection Everything\n")
        (self.root / "Facade.grd").write_text("theory Facade where\nimport Middle public\n")
        (self.root / "Outer.grd").write_text("theory Outer where\nimport Facade public\n")
        (self.root / "Top.grd").write_text("theory Top where\nimport Outer\nlemma top: shows ⊤ by (exact Base.fact)\n")
        extended = self.client.call("graded_commit", action="prepare", uri=base.as_uri(),
                                    text=base.read_text() + "lemma extra: shows ⊤ by (truth)\n")
        self.assertEqual(extended["dependants"], [
            {"theory": "Facade", "status": "imports only", "unjoinedImports": []},
            {"theory": "Library", "status": "imports only", "unjoinedImports": []},
            {"theory": "Middle", "status": "checked"},
            {"theory": "Outer", "status": "imports only", "unjoinedImports": []},
            {"theory": "Section", "status": "imports only", "unjoinedImports": ["Unrelated"]},
            {"theory": "Top", "status": "checked"}])
        self.assertIn("breaks the importing theory Top", self.client.error(
            "graded_commit", action="prepare", uri=base.as_uri(), replacements=[{"old": "lemma fact", "new": "lemma renamed"}]))

    def test_prepare_refuses_a_conflict_where_imports_are_joined(self):
        instance = ("instance Lib.pointed Lib.colour where\n  def point : Lib.colour where\n"
                    "    point = Lib.Red\nby truth\n")
        (self.root / "Lib.grd").write_text("theory Lib where\nclass pointed α where\n  point : α\ndata colour = Red | Green nat\n")
        (self.root / "Left.grd").write_text("theory Left where\nimport Lib\n" + instance)
        right = self.root / "Right.grd"
        right.write_text("theory Right where\nimport Lib\nlemma fine: shows ⊤ by (truth)\n")
        (self.root / "Join.grd").write_text("theory Join where\nimport Left\nimport Right\n")
        # Left is not loaded for the join: until a load has checked it, the
        # join leaves it out and says so.
        cold = self.client.call("graded_commit", action="prepare", uri=right.as_uri(), text=right.read_text() + instance)
        self.assertEqual(cold["dependants"], [{"theory": "Join", "status": "imports only", "unjoinedImports": ["Left"]}])
        self.client.call("graded_context", imports=["Left"])
        self.assertIn("breaks the importing theory Join", self.client.error(
            "graded_commit", action="prepare", uri=right.as_uri(), text=right.read_text() + instance))

    def test_live_resume_and_commit_to_disk(self):
        # Start the live authority, then reconnect MCP to it.
        self.client.close()
        editor = Client(self.root, lsp=True)
        self.client = Client(self.root)
        try:
            uri = (self.root / "Example.grd").as_uri()
            def published(version):
                return editor.next(lambda message: message.get("method") == "textDocument/publishDiagnostics"
                                   and message["params"]["uri"] == uri
                                   and message["params"]["version"] == version)

            before = ("theory Example where\nlemma identity: shows p ==> p\nproof -\n"
                      "  fix p : prop\n  assume h: p\n  show p by (unknown)\nqed\n")
            (self.root / "Example.grd").write_text(before)
            editor.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "graded", "version": 1, "text": before}})
            published(1)
            captured = self.client.call("graded_context", uri=uri, version=1, line=4, character=len("  assume h: p"))
            self.assertIsNotNone(captured["branch"])
            self.assertNotIn("context", captured["branch"])
            self.assertEqual(captured["branch"]["goalCount"], 1)
            result = self.client.call("graded_experiment", branch=captured["branch"]["branch"], commands="show p by (exact h)")
            materialized = self.client.call("graded_materialize", branch=result["branch"])
            lines = before.splitlines(keepends=True)
            span = materialized["replace"]["range"]
            def offset(position):
                return sum(map(len, lines[:position["line"]])) + position["character"]
            after = before[:offset(span["start"])] + materialized["source"] + before[offset(span["end"]):]
            prepared = self.client.call("graded_commit", action="prepare", uri=uri, version=1, text=after)
            # An open, clean buffer never receives the edit: the file is
            # replaced on disk and the editor reloads it.
            receipt = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="editor")
            self.assertEqual(receipt["status"], "applied")
            self.assertTrue(receipt["saved"])
            self.assertEqual((self.root / "Example.grd").read_text(), after)
            editor.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": after}]})
            # Once the buffer matches the file again, an edit can be prepared.
            published(2)
            prepared = self.client.call("graded_commit", action="prepare", uri=uri, version=2, text=after + "\n")
            self.assertEqual(prepared["baseDigest"], hashlib.blake2b(after.encode(), digest_size=32).hexdigest())
            # Unsaved editor changes are never overwritten: preparing and
            # applying are both refused.
            unsaved = after + "\n\n"
            editor.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": unsaved}]})
            published(3)
            refused = self.client.error("graded_commit", action="prepare", uri=uri, text=unsaved + "\n")
            self.assertIn("unsaved changes", refused)
            refusal = self.client.error("graded_apply", token=prepared["token"],
                                        idempotencyKey="unsaved")
            self.assertIn("unsaved changes", refusal)
            self.assertEqual((self.root / "Example.grd").read_text(), after)
        finally:
            self.client.close()
            editor.close()
            self.client = Client(self.root)

    def test_theories_the_editor_checked_load_without_rechecking(self):
        # Research shares the editor's engine: once the editor has checked a
        # theory, a context importing it checks no theory at all.
        self.client.close()
        self.write_layered_library()
        editor = Client(self.root, lsp=True)
        self.client = Client(self.root)
        try:
            top = self.root / "Top.grd"
            editor.send("textDocument/didOpen", {"textDocument": {
                "uri": top.as_uri(), "languageId": "graded", "version": 1, "text": top.read_text()}})
            editor.next(lambda m: m.get("method") == "graded/status" and m["params"]["uri"] == top.as_uri()
                        and m["params"]["state"] == "checked")
            loaded = self.client.call("graded_context", imports=["Top"])
            self.assertEqual(loaded["usage"]["theorySteps"], 0)
        finally:
            self.client.close()
            editor.close()
            self.client = Client(self.root)

    def test_live_dependency_buffers_are_compared_by_text(self):
        self.client.close()
        dependency = self.root / "Dependency.grd"
        text = "theory Dependency where\nlemma ok: shows ⊤ by (truth)\n\n"
        dependency.write_text(text)
        destination = self.root / "Example.grd"
        destination.write_text("theory Example where import Dependency  ")
        after = "theory Example where import Dependency  lemma x: shows ⊤ by (truth) "
        editor = Client(self.root, lsp=True)
        self.client = Client(self.root)
        try:
            uri = dependency.as_uri()
            def prepare():
                return self.client.call("graded_commit", action="prepare", uri=destination.as_uri(), text=after)["token"]
            def published(version):
                editor.next(lambda m: m.get("method") == "textDocument/publishDiagnostics"
                            and m["params"]["uri"] == uri and m["params"]["version"] == version)
            def apply(token, key):
                return self.client.request("tools/call", {"name": "graded_apply",
                    "arguments": {"token": token, "idempotencyKey": key}})
            # Closing an unchanged dependency buffer, with other research in
            # between, leaves the prepared check valid.
            editor.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "graded", "version": 3, "text": text}})
            published(3)
            token = prepare()
            editor.send("textDocument/didClose", {"textDocument": {"uri": uri}})
            deadline = time.monotonic() + PATIENCE
            while self.client.call("graded_status")["liveDocuments"] and time.monotonic() < deadline:
                time.sleep(0.01)
            context = self.client.call("graded_context", imports=["Dependency"])["context"]
            goal = self.client.call("graded_formulate", context=context, declaration="lemma t: shows ⊤")["branch"]
            self.client.call("graded_experiment", branch=goal, method="auto")
            receipt = apply(token, "closed")
            self.assertFalse(receipt.get("isError"), receipt)
            self.assertIn("lemma x", destination.read_text())
            # A commit is checked against its dependencies on disk, which an
            # unsaved buffer does not change.
            destination.write_text("theory Example where import Dependency  ")
            editor.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "graded", "version": 1, "text": text + "\n"}})
            published(1)
            token = prepare()
            receipt = apply(token, "unsaved")
            self.assertFalse(receipt.get("isError"), receipt)
            self.assertIn("lemma x", destination.read_text())
            # A change on disk is a genuine change, which applying rechecks.
            destination.write_text("theory Example where import Dependency  ")
            token = prepare()
            dependency.write_text(text + "\n\n")
            receipt = self.client.call("graded_apply", token=token, idempotencyKey="changed")
            self.assertTrue(receipt["refreshed"])
            self.assertIn("lemma x", destination.read_text())
        finally:
            self.client.close()
            editor.close()
            self.client = Client(self.root)

    def test_live_failed_captures_share_local_type_identity(self):
        self.client.close()
        editor = Client(self.root, lsp=True)
        self.client = Client(self.root)
        try:
            uri = (self.root / "Example.grd").as_uri()
            text = ("theory Example where\ndata flag = Off | On nat\n"
                    "lemma identity: shows Off = Off\nproof -\n"
                    "  show Off = Off by (unknown)\nqed\n")
            editor.send("textDocument/didOpen", {"textDocument": {
                "uri": uri, "languageId": "graded", "version": 1, "text": text}})
            editor.next(lambda m: m.get("method") == "textDocument/publishDiagnostics")
            captures = [self.client.call("graded_context", uri=uri, version=1,
                line=4, character=2)["branch"]["branch"] for _ in range(2)]
            child = self.client.call("graded_formulate", branch=captures[0], declaration="show Off = Off")
            proved = self.client.call("graded_experiment", branch=child["branch"], method="refl")
            joined = self.client.call("graded_compose", branch=captures[1], proof=proved["branch"])
            self.assertEqual(joined["status"], "proved")
        finally:
            self.client.close()
            editor.close()
            self.client = Client(self.root)


class LibraryTests(unittest.TestCase):
    """A session on a library's root reads the libraries it requires, found
    beside it, admits imports as the library does, and writes only its own."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-mcp-libraries-")
        self.shelf = pathlib.Path(self.temp.name).resolve()
        def write(relative, text):
            path = self.shelf / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        write("base/library.json", '{"name": "base", "namespaces": ["Base"]}\n')
        write("base/Base/Fact.grd", "theory Base.Fact where\nlemma fact: shows ⊤ by (truth)\n")
        write("other/library.json", '{"name": "other", "namespaces": ["Other"]}\n')
        write("other/Other/Fact.grd", "theory Other.Fact where\n")
        write("user/library.json", '{"name": "user", "requires": ["base"], "namespaces": ["User"]}\n')
        write("user/User/User.grd", "/// The library's theories.\ntheory User.User where\n\nimport User.Top public\n")
        write("user/User/Top.grd", "/// The top.\ntheory User.Top where\n\nimport Base.Fact\n")
        self.client = Client(self.shelf / "user")

    def tearDown(self):
        self.client.close()
        self.temp.cleanup()

    def test_a_session_reads_its_requirements_and_changes_only_its_own_library(self):
        top = (self.shelf / "user/User/Top.grd").as_uri()
        context = self.client.call("graded_context", theory="User.Top")["context"]
        branch = self.client.call("graded_formulate", context=context,
                                  declaration="lemma top: shows ⊤")["branch"]
        proved = self.client.call("graded_experiment", branch=branch, method="(exact Base.Fact.fact)")
        self.assertEqual(proved["status"], "proved")
        prepared = self.client.call("graded_commit", action="prepare", uri=top,
                                    text="/// The top.\ntheory User.Top where\n\nimport Base.Fact\n\n"
                                         "/// The truth, from the base library.\nlemma top: shows ⊤ by (exact Base.Fact.fact)\n")
        self.assertTrue(prepared["token"])
        refused = self.client.failure("graded_commit", action="prepare", uri=top,
                                      text="/// The top.\ntheory User.Top where\n\nimport Other.Fact\n")
        self.assertEqual(refused["code"], "import.boundary")
        self.assertIn("library owns the theory Other.Fact", refused["error"])
        fact = self.shelf / "base/Base/Fact.grd"
        refused = self.client.failure("graded_commit", action="prepare", uri=fact.as_uri(), text="theory Base.Fact where\n")
        self.assertEqual(refused["code"], "commit.read_only")
        self.assertIn("belongs to the library base, not user", refused["error"])
        self.assertEqual(fact.read_text(), "theory Base.Fact where\nlemma fact: shows ⊤ by (truth)\n")
        refused = self.client.failure("graded_commit", action="prepare", uri=(self.shelf / "user/User/Extra.grd").as_uri(),
                                      text="/// Another.\ntheory User.Extra where\n")
        self.assertEqual(refused["code"], "commit.structure")
        self.assertIn("User.User: missing public import User.Extra", refused["error"])


    def test_the_editor_checks_a_requirement_s_file_and_refuses_an_unrequired_import(self):
        editor = Client(self.shelf / "user", lsp=True)
        try:
            def published(uri):
                return editor.next(lambda message: message.get("method") == "textDocument/publishDiagnostics"
                                   and message["params"]["uri"] == uri)["params"]["diagnostics"]
            fact = self.shelf / "base/Base/Fact.grd"
            editor.send("textDocument/didOpen", {"textDocument": {
                "uri": fact.as_uri(), "languageId": "graded", "version": 1, "text": fact.read_text()}})
            self.assertEqual(published(fact.as_uri()), [])
            top = self.shelf / "user/User/Top.grd"
            editor.send("textDocument/didOpen", {"textDocument": {
                "uri": top.as_uri(), "languageId": "graded", "version": 1, "text": "theory User.Top where\nimport Other.Fact\n"}})
            codes = [diagnostic.get("code") for diagnostic in published(top.as_uri())]
            self.assertIn("import.boundary", codes)
        finally:
            editor.close()

class LibraryMoveTests(unittest.TestCase):
    """A session naming other libraries writable moves theories unchanged
    into a library its batch creates, checked with every library together."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-mcp-move-")
        self.shelf = pathlib.Path(self.temp.name).resolve()
        def write(relative, text):
            path = self.shelf / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        write("math/library.json", '{"name": "math", "namespaces": ["Language", "Prelude"]}\n')
        write("math/Prelude/Prelude.grd", "theory Prelude.Prelude where\n")
        write("math/Language/Language.grd",
              "theory Language.Language where\n\nimport Language.Other public\nimport Language.Sail.Sail public\n")
        write("math/Language/Other.grd", "theory Language.Other where\nlemma fact: shows ⊤ by (truth)\n")
        write("math/Language/Sail/Sail.grd", "theory Language.Sail.Sail where\n\nimport Language.Sail.Basic public\n")
        write("math/Language/Sail/Basic.grd",
              "theory Language.Sail.Basic where\n\nimport Language.Other\nlemma basic: shows ⊤ by (exact Language.Other.fact)\n")

    def tearDown(self):
        self.temp.cleanup()

    def relocation(self, name):
        relative = name.replace(".", "/") + ".grd"
        source = self.shelf / "math" / relative
        return {"uri": (self.shelf / "sail" / relative).as_uri(),
                "moveFrom": {"uri": source.as_uri(),
                             "baseDigest": hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest()}}

    def test_a_batch_creates_a_library_and_moves_theories_into_it(self):
        client = Client(self.shelf / "math", options=("--standalone", "--writable-library", "sail"))
        try:
            manifest = '{"name": "sail", "requires": ["math"], "namespaces": ["Language.Sail"]}\n'
            umbrella = {"uri": (self.shelf / "math/Language/Language.grd").as_uri(),
                        "text": "theory Language.Language where\n\nimport Language.Other public\n"}
            partial = client.failure("graded_commit", action="prepare", edits=[
                {"uri": (self.shelf / "sail/library.json").as_uri(), "text": manifest},
                self.relocation("Language.Sail.Basic"), umbrella])
            self.assertEqual(partial["code"], "commit.structure")
            self.assertIn("Language.Sail.Sail: the library sail owns it", partial["error"])
            prepared = client.call("graded_commit", action="prepare", edits=[
                {"uri": (self.shelf / "sail/library.json").as_uri(), "text": manifest},
                self.relocation("Language.Sail.Basic"), self.relocation("Language.Sail.Sail"), umbrella])
            self.assertEqual([edit["kind"] for edit in prepared["edits"]],
                             ["manifest", "relocation", "relocation", "theory"])
            receipt = client.call("graded_apply", token=prepared["token"], idempotencyKey="move")
            self.assertEqual(receipt["status"], "applied")
            self.assertEqual((self.shelf / "sail/library.json").read_text(), manifest)
            self.assertEqual(list((self.shelf / "math/Language/Sail").glob("*.grd")), [])
            self.assertIn("lemma basic", (self.shelf / "sail/Language/Sail/Basic.grd").read_text())
            # The session reads the moved theory from the library it moved to.
            context = client.call("graded_context", theory="Language.Sail.Basic")["context"]
            branch = client.call("graded_formulate", context=context, declaration="lemma again: shows ⊤")["branch"]
            self.assertEqual(client.call("graded_experiment", branch=branch,
                                         method="(exact Language.Sail.Basic.basic)")["status"], "proved")
        finally:
            client.close()

    def test_only_the_process_serving_research_names_libraries_writable(self):
        run = subprocess.run([MCP, "--root", str(self.shelf / "math"), "--writable-library", "sail"],
                             stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=PATIENCE)
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertIn("--writable-library applies to the process serving research", run.stderr)

class OptionTests(unittest.TestCase):
    def test_research_waits_must_be_positive_and_finite(self):
        with tempfile.TemporaryDirectory(prefix="graded-options-") as root:
            for program in (MCP, LSP):
                for option in ("--research-grace",):
                    for value in ("0", "inf"):
                        run = subprocess.run([program, "--root", root, option, value],
                            stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=PATIENCE)
                        self.assertEqual(run.returncode, 2, run.stderr)
                        self.assertIn(f"{option} must be positive and finite", run.stderr)

    def test_research_and_editor_servers_check_proofs_in_order(self):
        # Research never forks proofs across domains, and no server option
        # asks it to: an agent reads only final results, never a proof
        # still running.
        with tempfile.TemporaryDirectory(prefix="graded-options-") as root:
            for program in (MCP, LSP):
                run = subprocess.run([program, "--root", root, "--fork-proofs"],
                    stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=PATIENCE)
                self.assertEqual(run.returncode, 2, run.stderr)
                self.assertIn("--fork-proofs", run.stderr)
            client = Client(pathlib.Path(root))
            try:
                tools = client.request("tools/list", {})["tools"]
                arguments = [name for tool in tools for name in tool["inputSchema"]["properties"]]
                self.assertTrue(arguments)
                self.assertFalse([name for name in arguments if "fork" in name.lower()])
            finally:
                client.close()


if __name__ == "__main__":
    unittest.main()
