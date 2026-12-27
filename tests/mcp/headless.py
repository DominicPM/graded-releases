"""Independent stdio clients share a real headless research authority."""
import concurrent.futures
import json
import os
import pathlib
import select
import socket
import subprocess
import tempfile
import time
import unittest

from dogfood import Client, MCP, PATIENCE, socket_path


def endpoint(root, headless=True):
    return socket_path(root, ".research.sock" if headless else ".sock")


class Daemon:
    def __init__(self, root, options=()):
        self.process = subprocess.Popen([MCP, "--serve", "--root", str(root), "--jobs", "2", "--memory-limit", "256", *options],
                                        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        deadline = time.monotonic() + PATIENCE
        messages = []
        try:
            while time.monotonic() < deadline:
                if not select.select([self.process.stderr], [], [], max(0.01, deadline - time.monotonic()))[0]:
                    break
                line = self.process.stderr.readline().decode()
                if not line:
                    break
                messages.append(line)
                if "shared headless authority listening" in line:
                    return
            raise RuntimeError("headless startup failed: " + "".join(messages))
        except Exception:
            self.close(kill=True)
            raise

    def close(self, kill=False):
        if self.process.poll() is None:
            self.process.kill() if kill else self.process.terminate()
        try:
            self.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
            raise
        finally:
            self.process.stdout.close()
            self.process.stderr.close()


class HeadlessTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-headless-")
        self.root = pathlib.Path(self.temp.name).resolve()
        self.clients = []
        self.daemons = []

    def tearDown(self):
        for client in reversed(self.clients):
            client.close()
        for daemon in reversed(self.daemons):
            daemon.close()
        self.assertFalse(endpoint(self.root).exists())
        self.temp.cleanup()

    def daemon(self, options=()):
        daemon = Daemon(self.root, options)
        self.daemons.append(daemon)
        return daemon

    def client(self, root=None, **options):
        client = Client(root or self.root, **options)
        self.clients.append(client)
        return client

    def raw_required(self, root=None):
        wire = "".join(json.dumps(message) + "\n" for message in [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "graded_status", "arguments": {}}}])
        result = subprocess.run([MCP, "--require-shared", "--root", str(root or self.root)], input=wire,
                                text=True, capture_output=True, timeout=PATIENCE)
        self.assertEqual(result.returncode, 0, result.stderr)
        replies = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(replies), 2)
        # Initialization is refused as a protocol error, and the tool call as a
        # failed tool result, both with the stable code of a tool's failure.
        initialized, called = replies
        self.assertEqual(initialized["error"]["code"], -32001, initialized)
        self.assertTrue(called["result"]["isError"], called)
        for failure in (initialized["error"]["data"], called["result"]["structuredContent"]):
            self.assertEqual((failure["code"], failure["retryable"]), ("research.unavailable", True))
            self.assertIn("No standalone service was created", failure["error"])
        return result

    def test_required_absence_and_wrong_root_never_create_local_authorities(self):
        self.raw_required()
        self.daemon()
        other = self.root / "other"
        other.mkdir()
        self.raw_required(other)

    def test_a_refusing_authority_cannot_trigger_standalone_fallback(self):
        path = endpoint(self.root)
        server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            server.bind(str(path))
            os.chmod(path, 0o600)
            server.listen(1)
            def refuse():
                connection, _ = server.accept()
                with connection, connection.makefile("rb") as incoming:
                    self.assertEqual(json.loads(incoming.readline())["graded"], "attach")
                    connection.sendall(json.dumps({"graded": "refused", "build": "another-build",
                                                   "reason": "different headless build"}).encode() + b"\n")
            with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
                task = pool.submit(refuse)
                self.assertIn("different headless build", self.raw_required().stderr)
                task.result(timeout=PATIENCE)
        finally:
            server.close()
            path.unlink(missing_ok=True)

    def test_clients_share_cache_jobs_budget_and_keep_handles_private(self):
        daemon = self.daemon()
        first = self.client(options=("--require-shared", "--jobs", "7"))
        second = self.client(options=("--require-shared",))
        statuses = [client.call("graded_status") for client in (first, second)]
        self.assertTrue(all(status["engine"] == "shared-headless" for status in statuses))
        self.assertTrue(all(status["processId"] == daemon.process.pid for status in statuses))
        self.assertTrue(all(status["theoryJobs"] == 2 for status in statuses))
        self.assertTrue(all(status["operationCapacity"] == 4 for status in statuses))
        self.assertTrue(all(status["memory"]["budgetBytes"] == 256 * 1024 * 1024
                            and status["memory"]["budgetSource"] == "explicit" for status in statuses))
        self.assertEqual(statuses[0]["connections"], 2)
        with tempfile.TemporaryDirectory(prefix="graded-root-alias-") as directory:
            alias = pathlib.Path(directory) / "root"
            alias.symlink_to(self.root, target_is_directory=True)
            same = self.client(alias, options=("--require-shared",))
            self.assertEqual(same.call("graded_status")["processId"], daemon.process.pid)
            self.clients.remove(same)
            same.close()
        context = first.call("graded_context")["context"]
        self.assertEqual(second.failure("graded_formulate", context=context,
                                        declaration="lemma private: shows p ⇒ p")["code"], "handle.unknown")
        uri = (self.root / "Shared.grd").as_uri()
        prepared = first.call("graded_commit", uri=uri,
                              text="theory Shared where\nlemma identity: shows p ⇒ p by (intro; assumption)\n", checkDependants=False)
        first.call("graded_apply", token=prepared["token"], idempotencyKey="headless-shared")
        first_context = first.call("graded_context", theory="Shared")["context"]
        second_context = second.call("graded_context", theory="Shared")["context"]
        left, right = first.call("graded_status"), second.call("graded_status")
        self.assertEqual(left["theoryCache"], right["theoryCache"])
        self.assertGreater(left["theoryCache"]["canonical"], 0)
        for client, handles in ((first, [context, prepared["token"], first_context]),
                                (second, [second_context])):
            for handle in handles:
                client.call("graded_manage", action="release", handles=[handle])
        self.assertEqual(first.call("graded_status")["workspaceObjects"], 0)
        self.assertEqual(endpoint(self.root).stat().st_mode & 0o777, 0o600)
        self.assertFalse(endpoint(self.root, False).exists())
        independent = self.client(options=("--standalone",))
        status = independent.call("graded_status")
        self.assertEqual(status["engine"], "standalone")
        self.assertEqual(status["processId"], independent.process.pid)

    def test_editor_appearing_later_keeps_unsaved_publication_guard(self):
        self.daemon()
        old = self.client(options=("--require-shared",))
        uri = (self.root / "Guarded.grd").as_uri()
        text = "theory Guarded where\nlemma identity: shows p ⇒ p by (intro; assumption)\n"
        prepared = old.call("graded_commit", uri=uri, text=text, checkDependants=False)
        old.call("graded_apply", token=prepared["token"], idempotencyKey="headless-guard")
        old_context = old.call("graded_context")["context"]
        editor = self.client(lsp=True)
        editor.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "graded", "version": 1, "text": text + "\n"}})
        new = self.client(options=("--require-shared",))
        self.assertEqual(new.call("graded_status")["engine"], "editor")
        self.assertEqual(old.call("graded_status")["engine"], "shared-headless")
        self.assertEqual(new.failure("graded_formulate", context=old_context,
                                     declaration="lemma foreign: shows p ⇒ p")["code"], "handle.unknown")
        deadline = time.monotonic() + PATIENCE
        while True:
            result = old.request("tools/call", {"name": "graded_commit", "arguments": {"uri": uri, "text": text + "\n\n", "checkDependants": False}})
            if result.get("isError"):
                self.assertEqual(result["structuredContent"]["code"], "commit.unsaved")
                break
            if time.monotonic() >= deadline:
                self.fail("headless publication never observed the actual editor's unsaved buffer")
            time.sleep(0.02)

    def test_headless_research_reads_the_editors_unsaved_buffer(self):
        self.daemon()
        agent = self.client(options=("--require-shared",))
        self.assertEqual(agent.call("graded_status")["engine"], "shared-headless")
        path = self.root / "Drafted.grd"
        path.write_text("theory Drafted where\nlemma saved: shows ⊤ by truth\n")
        editor = self.client(lsp=True)
        editor.send("textDocument/didOpen", {"textDocument": {"uri": path.as_uri(), "languageId": "graded", "version": 3,
                                                              "text": "theory Drafted where\nlemma drafted: shows ⊤ by truth\n"}})
        deadline = time.monotonic() + PATIENCE
        while True:
            context = agent.call("graded_context", theory="Drafted")["context"]
            names = {item["name"] for item in agent.call("graded_inspect", handle=context, view="facts", query="Drafted")["items"]}
            if "Drafted.drafted" in names:
                self.assertNotIn("Drafted.saved", names)
                break
            if time.monotonic() >= deadline:
                self.fail("headless research never read the editor's unsaved buffer: " + ", ".join(sorted(names)))
            time.sleep(0.05)

    def test_commits_check_importers_on_disk_whatever_editors_hold(self):
        self.daemon()
        agent = self.client(options=("--require-shared",))
        base = self.root / "Base.grd"
        base.write_text("theory Base where\nlemma kept: shows ⊤ by truth\n")
        broken, masking = self.root / "Broken.grd", self.root / "Masking.grd"
        broken.write_text("theory Broken where\nimport Base\n")
        masking.write_text("theory Masking where\nimport Base\nlemma again: shows ⊤ by (exact Base.kept)\n")
        editor = self.client(lsp=True)
        # Unsaved buffers: one importer broken, the other no longer using Base.kept.
        for path, text in [(broken, "theory Broken where\nimport Base\nlemma wrong: shows ⊥ by truth\n"),
                           (masking, "theory Masking where\nimport Base\n")]:
            editor.send("textDocument/didOpen", {"textDocument": {"uri": path.as_uri(), "languageId": "graded", "version": 2, "text": text}})
        deadline = time.monotonic() + PATIENCE
        while "Masking.again" in json.dumps(agent.call("graded_inspect", view="facts", query="again",
                                                       handle=agent.call("graded_context", theory="Masking")["context"])):
            if time.monotonic() >= deadline:
                self.fail("the editor's buffers never reached headless research")
            time.sleep(0.05)
        # A broken importer buffer does not break the prepare, and what is applied is what was checked on disk.
        extended = "theory Base where\nlemma kept: shows ⊤ by truth\nlemma added: shows ⊤ by truth\n"
        prepared = agent.call("graded_commit", uri=base.as_uri(), text=extended)
        self.assertTrue(prepared["importable"])
        self.assertEqual({entry["theory"] for entry in prepared["dependants"]}, {"Broken", "Masking"})
        self.assertEqual(agent.call("graded_apply", token=prepared["token"], idempotencyKey="disk-importers")["status"], "applied")
        self.assertEqual(base.read_text(), extended)
        # An importer whose buffer no longer needs Base.kept does not mask its file's need of it.
        failure = agent.failure("graded_commit", uri=base.as_uri(), text="theory Base where\nlemma added: shows ⊤ by truth\n")
        self.assertIn("Masking", json.dumps(failure))
        self.assertNotIn("Broken", json.dumps(failure))

    def test_an_idle_authority_stops_only_once_no_agent_or_editor_needs_it(self):
        daemon = self.daemon(("--idle-seconds", "1", "--detach"))
        agent = self.client(options=("--require-shared",))
        self.assertEqual(agent.call("graded_status")["processId"], daemon.process.pid)
        time.sleep(3)
        self.assertIsNone(daemon.process.poll(), "the authority stopped while an agent was connected")
        editor = self.client(lsp=True)
        agent.close()
        self.clients.remove(agent)
        time.sleep(3)
        self.assertIsNone(daemon.process.poll(), "the authority stopped while an editor window was open")
        editor.close()
        self.clients.remove(editor)
        self.assertEqual(daemon.process.wait(timeout=PATIENCE), 0)
        self.assertFalse(endpoint(self.root).exists())

    def test_startup_race_cleanup_and_fourteen_clients(self):
        def start(_):
            try:
                return Daemon(self.root)
            except RuntimeError as error:
                return str(error)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(start, range(2)))
        winners = [value for value in results if isinstance(value, Daemon)]
        self.daemons.extend(winners)
        self.assertEqual(len(winners), 1, results)
        self.assertTrue(any("already serves this root" in value for value in results if isinstance(value, str)))
        with concurrent.futures.ThreadPoolExecutor(max_workers=14) as pool:
            clients = list(pool.map(lambda _: Client(self.root, options=("--require-shared",)), range(14)))
        self.clients.extend(clients)
        statuses = [client.call("graded_status") for client in clients]
        self.assertTrue(all(status["processId"] == winners[0].process.pid for status in statuses))
        self.assertTrue(all(status["connections"] == 14 for status in statuses))
        extras = [self.client(options=("--require-shared",)) for _ in range(2)]
        refused = self.raw_required()
        self.assertIn("already serves 16 agents", refused.stderr)
        self.clients.remove(extras[0])
        extras[0].close()
        admitted = self.client(options=("--require-shared",))
        self.assertEqual(admitted.call("graded_status")["processId"], winners[0].process.pid)

    def test_disconnect_restart_and_job_cancellation_keep_shared_ownership(self):
        daemon = self.daemon()
        client = self.client(options=("--require-shared",))
        context = client.call("graded_context")["context"]
        goal = client.call("graded_formulate", context=context,
                           declaration="lemma identity: shows p ⇒ p")["branch"]
        job = client.call("graded_manage", action="submit", tool="graded_experiment",
                          arguments={"branch": goal, "method": "intro; assumption"})["job"]
        cancelled = client.call("graded_manage", action="cancel", handle=job)
        # A small proof may finish before the cancellation arrives; a job still
        # running must report it requested.
        self.assertTrue(cancelled["cancellationRequested"] or cancelled["status"] == "completed", cancelled)
        daemon.close(kill=True)
        reply = client.send_request("tools/call", {"name": "graded_status", "arguments": {}})
        failed = client.next(lambda message: message.get("id") == reply)
        failure = failed["result"]["structuredContent"]
        self.assertIn(failure["code"], ("research.unavailable", "research.authority_lost"))
        self.assertNotIn("continues in a standalone service", failure["error"])
        restarted = self.daemon()
        self.assertEqual(client.call("graded_status")["processId"], restarted.process.pid)
        # The killed authority's handles are refused as lost, by name.
        stale = client.failure("graded_formulate", context=context, declaration="lemma stale: shows p ⇒ p")
        self.assertEqual(stale["code"], "handle.lost")
        self.assertIn(context, stale["error"])


if __name__ == "__main__":
    unittest.main()
