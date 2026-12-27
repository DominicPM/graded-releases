"""graded_mcp attaches to a language server of any build speaking its bridge
protocol, and keeps serving when it cannot attach or when the language
server goes away, saying why in graded_status."""
import json
import os
import pathlib
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest

# The research probe, listening as a language server of another build.
PROBE = str(pathlib.Path(sys.argv.pop(3)).resolve())

# dogfood.py takes graded_mcp and graded_lsp.
from dogfood import Client, PATIENCE, socket_path


class AttachmentTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-attachment-")
        self.root = pathlib.Path(self.temp.name).resolve()
        self.clients = []

    def tearDown(self):
        for client in reversed(self.clients):
            client.close()
        self.temp.cleanup()

    def connect(self, **options):
        client = Client(self.root, **options)
        self.clients.append(client)
        return client

    def disconnect(self, client):
        self.clients.remove(client)
        return client.close()

    def test_status_and_server_info_name_the_build(self):
        client = self.connect()
        status = client.call("graded_status")
        self.assertEqual(status["engine"], "standalone")
        self.assertEqual(status["build"], client.initialized["serverInfo"]["version"])
        self.assertRegex(status["build"], "^[0-9a-f]{64}$")
        self.assertIn("serves this root", status["fallback"])

    def test_an_attached_agent_exits_when_its_input_closes(self):
        """The language server keeps a duplicate of each agent's connection
        until it reclaims the finished client, and an agent awaits the end of
        its connection before exiting: an agent whose input closes must not
        wait for another agent to arrive, or for the server to exit. The wait
        is bounded here, since the failure to catch is a hang."""
        self.connect(lsp=True)
        client = self.connect()
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        self.clients.remove(client)
        client.process.stdin.close()
        try:
            client.process.wait(timeout=PATIENCE)
        except subprocess.TimeoutExpired:
            client.process.kill()
            client.process.wait()
            raise
        finally:
            stderr = client.process.stderr.read().decode()
            client.process.stdout.close()
            client.process.stderr.close()
        self.assertEqual(client.process.returncode, 0, stderr)
        self.assertIn("attached to the language server", stderr)

    def test_research_continues_when_the_language_server_exits(self):
        editor = self.connect(lsp=True)
        client = self.connect()
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        context = client.call("graded_context")["context"]
        self.disconnect(editor)
        # The session carries on without initializing again; handles the
        # language server issued are gone, and a call naming one is told so.
        self.assertEqual(client.call("graded_status")["engine"], "standalone")
        failure = client.failure("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")
        self.assertEqual(failure["code"], "handle.lost")
        self.assertIn(context, failure["error"])
        context = client.call("graded_context")["context"]
        goal = client.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]
        self.assertEqual(client.call("graded_experiment", branch=goal, method="intro; assumption")["status"], "proved")
        self.assertIn("continuing with a standalone research service", self.disconnect(client))

    def test_handles_of_a_restarted_language_server_are_reported_lost(self):
        """An editor that restarts its language server hands the session to
        the new one; a job, context or other handle of the old one is then
        refused as lost, naming it, not as unknown to the new server."""
        editor = self.connect(lsp=True)
        client = self.connect()
        first = client.call("graded_status")["processId"]
        context = client.call("graded_context")["context"]
        job = client.call("graded_manage", action="submit", tool="graded_context", arguments={})["job"]
        self.disconnect(editor)
        successor = self.connect(lsp=True)
        status = client.call("graded_status")
        self.assertEqual((status["engine"], status["processId"]), ("editor", successor.process.pid))
        self.assertNotEqual(first, successor.process.pid)
        failure = client.failure("graded_manage", action="poll", handle=job)
        self.assertEqual(failure["code"], "handle.lost")
        self.assertNotIn("retryable", failure)
        self.assertIn(job, failure["error"])
        self.assertIn("the language server closed the research connection", failure["error"])
        failure = client.failure("graded_manage", action="release", handles=[context, job])
        self.assertEqual(failure["code"], "handle.lost")
        self.assertIn(context, failure["error"])
        self.assertIn(job, failure["error"])
        # Handles the new server issues serve as usual.
        context = client.call("graded_context")["context"]
        goal = client.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]
        self.assertEqual(client.call("graded_experiment", branch=goal, method="intro; assumption")["status"], "proved")

    def test_a_call_cancelled_before_the_language_server_exits_is_not_answered(self):
        editor = Client(self.root, lsp=True)
        try:
            client = self.connect()
            self.assertEqual(client.call("graded_status")["engine"], "editor")
            # Stopped, the language server answers nothing, so both calls are
            # unanswered when it goes; only the one not cancelled is answered.
            os.kill(editor.process.pid, signal.SIGSTOP)
            cancelled = client.send_request("tools/call", {"name": "graded_status", "arguments": {}})
            client.send("notifications/cancelled", {"requestId": cancelled})
            awaited = client.send_request("tools/call", {"name": "graded_status", "arguments": {}})
            # The bridge answers an oversized line itself, once it has
            # forwarded everything before it: both calls reach the server.
            client.process.stdin.write(b" " * (16 * 1024 * 1024 + 1) + b"\n")
            client.process.stdin.flush()
            client.next(lambda message: "16 MiB" in message.get("error", {}).get("message", ""))
            os.kill(editor.process.pid, signal.SIGKILL)
            answer = client.next(lambda message: message.get("id") == awaited)
            failure = answer["result"]["structuredContent"]
            self.assertTrue(answer["result"]["isError"])
            self.assertEqual(failure["code"], "research.authority_lost")
            self.assertNotIn("retryable", failure)
            self.assertIn("outcome is unknown: the language server closed the research connection", failure["error"])
            # The bridge answers unanswered requests in the order they came,
            # so an answer to the cancelled one would have come first.
            self.assertFalse(client.answered(cancelled))
            self.assertEqual(client.call("graded_status")["engine"], "standalone")
            self.assertFalse(client.answered(cancelled))
        finally:
            editor.process.kill()
            editor.process.wait()
            for stream in (editor.process.stdin, editor.process.stdout, editor.process.stderr):
                stream.close()

    def test_options_for_a_standalone_service_are_reported_as_ignored_while_attached(self):
        self.connect(lsp=True)
        client = self.connect(options=("--jobs", "1", "--ml-timeout", "5"))
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        stderr = self.disconnect(client)
        self.assertIn("--jobs, --research-grace, --ml-timeout take effect only if", stderr)

    def test_handles_belong_to_their_connection(self):
        self.connect(lsp=True)
        first, second = self.connect(), self.connect()
        context = first.call("graded_context")["context"]
        goal = first.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]
        self.assertIn("unknown or released", second.error("graded_inspect", handle=goal))
        self.assertIn("unknown or released", second.error("graded_manage", action="checkpoint", handle=goal))
        self.assertEqual(first.call("graded_status")["objects"], 2)
        status = second.call("graded_status")
        self.assertEqual((status["objects"], status["workspaceObjects"], status["connections"]), (0, 2, 2))
        # Closing a connection releases its handles.
        self.disconnect(first)
        deadline = time.monotonic() + PATIENCE
        while second.call("graded_status")["connections"] != 1:
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)
        self.assertEqual(second.call("graded_status")["workspaceObjects"], 0)

    def test_a_language_server_of_another_build_is_attached(self):
        probe = subprocess.Popen([PROBE, "--root", str(self.root), "--research-grace", "1", "--listen"],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        try:
            self.assertTrue(probe.stdout.readline().startswith("listening "))
            client = self.connect()
            status = client.call("graded_status")
            # The authority reports its own build and process.
            self.assertEqual((status["build"], status["processId"]), ("research-probe", probe.pid))
            self.assertIsNone(status["fallback"])
            # Its rules would decide an edit, so it prepares and applies none
            # unless the agent accepts them, and then each receipt says so.
            uri = (self.root / "Built.grd").as_uri()
            failure = client.failure("graded_commit", action="prepare", uri=uri, text="theory Built where\n")
            self.assertEqual(failure["code"], "commit.build_mismatch")
            self.assertIn("--allow-build-mismatch", failure["error"])
            self.assertEqual(client.failure("graded_apply", token="t", idempotencyKey="k")["code"], "commit.build_mismatch")
            stderr = self.disconnect(client)
            self.assertNotIn("not attaching", stderr)
            self.assertIn("graded_commit and graded_apply are refused with commit.build_mismatch", stderr)
            accepting = self.connect(options=("--allow-build-mismatch",))
            prepared = accepting.call("graded_commit", action="prepare", uri=uri, text="theory Built where\n")
            applied = accepting.call("graded_apply", token=prepared["token"], idempotencyKey="accepted")
            for receipt in (prepared, applied):
                self.assertEqual((receipt["build"], receipt["buildMismatch"]), ("research-probe", True))
                self.assertRegex(receipt["clientBuild"], "^[0-9a-f]{64}$")
            self.assertTrue((self.root / "Built.grd").exists())
        finally:
            probe.stdin.close()
            probe.wait(timeout=PATIENCE)
            probe.stdout.close()

    def test_an_authority_of_another_protocol_is_refused_visibly(self):
        path = socket_path(self.root)
        listener = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        listener.bind(str(path))
        self.addCleanup(path.unlink)
        self.addCleanup(listener.close)
        listener.listen(8)
        def refuse():
            while True:
                try:
                    connection, _ = listener.accept()
                except OSError:
                    return
                with connection, connection.makefile("rb") as incoming:
                    if json.loads(incoming.readline()).get("graded") == "attach":
                        connection.sendall(json.dumps({"graded": "refused", "protocol": 0, "build": "ancient", "retry": False,
                                                       "reason": "the language server speaks bridge protocol 0"}).encode() + b"\n")
        threading.Thread(target=refuse, daemon=True).start()
        client = self.connect()
        status = client.call("graded_status")
        self.assertEqual(status["engine"], "standalone")
        self.assertIn("speaks bridge protocol 0", status["fallback"])
        self.assertIn("not attaching", self.disconnect(client))

    def test_a_standalone_session_attaches_to_an_editor_that_appears(self):
        client = self.connect()
        self.assertEqual(client.call("graded_status")["engine"], "standalone")
        context = client.call("graded_context")["context"]
        goal = client.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]
        early = self.root / "Early.grd"
        token = client.call("graded_commit", action="prepare", uri=early.as_uri(), text="theory Early where\n")["token"]
        job = client.call("graded_manage", action="submit", tool="graded_experiment",
                          arguments={"branch": goal, "method": "intro; assumption"})["job"]
        self.connect(lsp=True)
        # The next request attaches, without the client reconnecting.
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        # The standalone service still serves its own handles, jobs and tokens.
        self.assertEqual(client.call("graded_experiment", branch=goal, method="intro; assumption")["status"], "proved")
        self.assertEqual(client.await_job(job)["status"], "completed")
        self.assertEqual(client.call("graded_apply", token=token, idempotencyKey="early")["status"], "applied")
        self.assertEqual(early.read_text(), "theory Early where\n")
        # New work runs in the editor's service, and applies there.
        late = self.root / "Late.grd"
        token = client.call("graded_commit", action="prepare", uri=late.as_uri(), text="theory Late where\n")["token"]
        self.assertEqual(client.call("graded_apply", token=token, idempotencyKey="late")["status"], "applied")
        self.assertEqual(client.call("graded_status")["objects"], 1)
        self.assertIn("accepted the session", self.disconnect(client))

    def probe(self):
        """The research probe, listening as a language server of another
        build, whose editor buffers the test marks unsaved or saved."""
        probe = subprocess.Popen([PROBE, "--root", str(self.root), "--research-grace", "1", "--listen"],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.addCleanup(lambda: (probe.stdin.close(), probe.wait(timeout=PATIENCE), probe.stdout.close()))
        self.assertTrue(probe.stdout.readline().startswith("listening "))
        def mark(state, uri):
            probe.stdin.write(f"{state} {uri}\n")
            probe.stdin.flush()
            self.assertEqual(probe.stdout.readline().strip(), "ok")
        return mark

    def test_beside_an_editor_only_unsaved_buffers_refuse_a_standalone_apply(self):
        mark = self.probe()
        client = self.connect(options=("--standalone",))
        self.assertEqual(client.call("graded_status")["engine"], "standalone")
        path = self.root / "Example.grd"
        uri = path.as_uri()
        def prepare(text):
            return client.call("graded_commit", action="prepare", uri=uri, text=text)["token"]
        def apply(token, key):
            return client.request("tools/call", {"name": "graded_apply", "arguments": {"token": token, "idempotencyKey": key}})
        first = "theory Example where\n"
        self.assertFalse(apply(prepare(first), "clean").get("isError"))
        self.assertEqual(path.read_text(), first)
        # The editor asked has unsaved changes in the destination: applying,
        # and preparing, are refused, and the file is left alone.
        second = first + "lemma t: shows ⊤ by (truth)\n"
        token = prepare(second)
        mark("unsaved", uri)
        refusal = apply(token, "dirty")
        self.assertTrue(refusal["isError"])
        self.assertEqual(refusal["structuredContent"]["code"], "commit.unsaved")
        self.assertIn(uri, refusal["structuredContent"]["error"])
        self.assertEqual(client.failure("graded_commit", action="prepare", uri=uri, text=second)["code"], "commit.unsaved")
        self.assertEqual(path.read_text(), first)
        # Once they are saved, the same token applies.
        mark("saved", uri)
        self.assertEqual(apply(token, "dirty")["structuredContent"]["status"], "applied")
        self.assertEqual(path.read_text(), second)

    def test_an_editor_that_cannot_answer_the_buffer_query_refuses_an_apply(self):
        # A server built before the query closes the connection unanswered.
        path = socket_path(self.root)
        listener = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        listener.bind(str(path))
        self.addCleanup(path.unlink)
        self.addCleanup(listener.close)
        listener.listen(8)
        def serve():
            while True:
                try:
                    connection, _ = listener.accept()
                except OSError:
                    return
                with connection:
                    connection.makefile("rb").readline()
        threading.Thread(target=serve, daemon=True).start()
        client = self.connect(options=("--standalone",))
        destination = self.root / "Example.grd"
        # Preparing writes nothing, so it goes ahead; applying cannot know it
        # would lose no unsaved change, so it is refused.
        token = client.call("graded_commit", action="prepare", uri=destination.as_uri(), text="theory Example where\n")["token"]
        failure = client.failure("graded_apply", token=token, idempotencyKey="unknown")
        self.assertEqual(failure["code"], "commit.editor")
        self.assertIn("restart that language server", failure["error"])
        self.assertTrue(failure["retryable"])
        self.assertFalse(destination.exists())

    def test_handles_of_the_standalone_service_survive_a_language_server_restart(self):
        client = self.connect()
        def formulate(context):
            return client.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]
        def prove(goal):
            return client.call("graded_experiment", branch=goal, method="intro; assumption")["status"]
        standalone = formulate(client.call("graded_context")["context"])
        editor = self.connect(lsp=True)
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        before = formulate(client.call("graded_context")["context"])
        self.assertEqual(prove(before), "proved")
        # The language server restarts: while it is away, the standalone
        # service serves, and once it is back, the session attaches again.
        self.disconnect(editor)
        self.assertEqual(client.call("graded_status")["engine"], "standalone")
        self.assertEqual(prove(standalone), "proved")
        self.connect(lsp=True)
        self.assertEqual(client.call("graded_status")["engine"], "editor")
        after = formulate(client.call("graded_context")["context"])
        self.assertEqual(prove(after), "proved")
        self.assertEqual(prove(standalone), "proved")
        # Only the handles of the language server that exited are gone, and
        # are refused as lost.
        failure = client.failure("graded_experiment", branch=before, method="intro; assumption")
        self.assertEqual(failure["code"], "handle.lost")
        self.assertIn(before, failure["error"])
        stderr = self.disconnect(client)
        self.assertIn("continuing with a standalone research service", stderr)
        self.assertEqual(stderr.count("accepted the session"), 2)

    def test_a_waiting_language_server_takes_over_the_root_from_one_that_exits(self):
        first = self.connect(lsp=True)
        second = self.connect(lsp=True)
        client = self.connect()
        self.assertEqual(client.call("graded_status")["processId"], first.process.pid)
        # The first releases the root before it winds down, and the second,
        # which has kept trying for it, takes it over: the agent reattaches
        # without restarting, and is never served standalone meanwhile.
        self.disconnect(first)
        status = client.call("graded_status")
        self.assertEqual((status["engine"], status["processId"]), ("editor", second.process.pid))
        self.assertNotIn("continuing with a standalone", self.disconnect(client))

    def test_an_agent_beyond_the_limit_is_refused_and_served_standalone(self):
        self.connect(lsp=True)
        attached = [self.connect() for _ in range(16)]
        for client in attached:
            self.assertEqual(client.call("graded_status")["engine"], "editor")
        refused = self.connect()
        self.assertEqual(refused.call("graded_status")["engine"], "standalone")
        self.assertIn("already serves 16 agents", self.disconnect(refused))


if __name__ == "__main__":
    unittest.main()
