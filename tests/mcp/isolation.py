"""Cancellation and runaway operations never hold up the real MCP server, and
a publication interrupted at a boundary leaves an intent the next connection
replays. Both need the fault-injecting probe: the real server has no hooks to
spin at, or to pause an application at."""
import hashlib
import json
import pathlib
import queue
import socket
import subprocess
import tempfile
import threading
import time
import unittest

# dogfood.py takes the fault-injecting probe as its MCP executable.
from dogfood import Client, MCP, PATIENCE

# How long the probe gives an operation to stop before abandoning it.
GRACE = 0.5


class SocketClient(Client):
    """A connection to the probe's research socket, as an attached agent's."""
    def __init__(self, path):
        self.lsp = False
        self.output_schemas = None
        self.serial = 0
        self.responses = queue.Queue()
        self.seen = []
        self.socket =socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.socket.connect(path)
        self.input = self.socket.makefile("rb")
        self.output = self.socket.makefile("wb")
        self.output.write(json.dumps({"graded": "attach", "protocol": 1, "build": "research-probe"}).encode() + b"\n")
        self.output.flush()
        assert json.loads(self.input.readline())["graded"] == "attached"
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()
        self.initialized = self.request("initialize", {
            "protocolVersion": "2025-11-25", "capabilities": {},
            "clientInfo": {"name": "graded-isolation", "version": "1"}})
        self.send("notifications/initialized")

    def read(self):
        try:
            for line in self.input:
                self.responses.put(json.loads(line))
        except Exception as error:
            self.responses.put(error)

    def write(self, message):
        self.output.write(json.dumps(message).encode() + b"\n")
        self.output.flush()

    def close(self):
        self.socket.shutdown(socket.SHUT_RDWR)
        self.input.close()
        self.output.close()
        self.socket.close()
        return ""


class ConnectionTests(unittest.TestCase):
    """What one connection's runaway operations cost is that connection's."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-connections-")
        self.root = pathlib.Path(self.temp.name).resolve()
        self.probe = subprocess.Popen([MCP, "--root", str(self.root), "--research-grace", str(GRACE), "--listen"],
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        # The probe names the socket it serves.
        announcement, _, self.path = self.probe.stdout.readline().strip().partition(" ")
        self.assertEqual(announcement, "listening")
        self.clients = []

    def tearDown(self):
        for client in self.clients:
            client.close()
        self.probe.stdin.close()
        self.probe.wait(timeout=PATIENCE)
        self.probe.stdout.close()
        self.temp.cleanup()

    def connect(self):
        client = SocketClient(self.path)
        self.clients.append(client)
        return client

    def goal(self, client):
        context = client.call("graded_context")["context"]
        return client.call("graded_formulate", context=context, declaration="lemma identity: shows p ==> p")["branch"]

    def test_shutdown_during_client_handshakes(self):
        # Keep one attached client and several incomplete handshakes alive as
        # the listener stops. Shutdown must wake and join all of them.
        client = self.connect()
        waiting = []
        try:
            for _ in range(8):
                connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                connection.connect(self.path)
                waiting.append(connection)
            self.probe.stdin.close()
            self.probe.wait(timeout=PATIENCE)
        finally:
            for connection in waiting:
                connection.close()
            self.clients.remove(client)
            try:
                client.close()
            except OSError:
                client.input.close()
                client.output.close()
                client.socket.close()

    def test_abandoned_operations_slow_only_their_connection(self):
        runaway, other = self.connect(), self.connect()
        runaway_goal, other_goal = self.goal(runaway), self.goal(other)
        for _ in range(2):
            result = runaway.request("tools/call", {"name": "graded_experiment", "arguments": {
                "branch": runaway_goal, "method": "stubborn", "seconds": 1}})
            # A method that never returns ends the call, not in a pending
            # state but as a timeout, which is no verdict on the proof.
            self.assertEqual((result["structuredContent"]["code"], result["structuredContent"]["outcome"]),
                             ("research.timeout", "timeout"))
        status = runaway.call("graded_status")
        self.assertEqual((status["abandonedOperations"], status["available"]), (2, True))
        # Its runaways do not shut the connection out: it is still served,
        # one operation at a time while they hold its share.
        self.assertEqual(runaway.call("graded_experiment", branch=runaway_goal, method="intro; assumption")["status"],
                         "proved")
        spins = [runaway.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": runaway_goal, "method": "spin", "seconds": 600}}) for _ in range(2)]
        self.status_until(runaway, lambda status: (status["activeOperations"], status["queuedOperations"]) == (1, 1))
        # The other connection is served meanwhile, to its full share.
        status = other.call("graded_status")
        self.assertEqual((status["abandonedOperations"], status["workspaceAbandonedOperations"], status["available"]),
                         (0, 2, True))
        self.assertEqual(other.call("graded_experiment", branch=other_goal, method="intro; assumption")["status"],
                         "proved")
        # Once its runaways end, the connection has its share back.
        (self.root / "release").touch()
        status = self.status_until(runaway, lambda status: status["activeOperations"] == 2)
        self.assertEqual((status["abandonedOperations"], status["queuedOperations"]), (0, 0))
        for spin in spins:
            runaway.send("notifications/cancelled", {"requestId": spin})

    def status_until(self, client, predicate):
        deadline = time.monotonic() + PATIENCE
        while True:
            status = client.call("graded_status")
            if predicate(status):
                return status
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)


class IsolationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-isolation-")
        self.root = pathlib.Path(self.temp.name).resolve()
        self.open_client(GRACE)

    def open_client(self, grace):
        self.client = Client(self.root, grace=grace)
        self.context = self.client.call("graded_context")["context"]
        self.goal = self.client.call("graded_formulate", context=self.context,
            declaration="lemma identity: shows p ==> p")["branch"]

    def be_patient(self):
        # With a grace period no machine load exhausts, an operation that
        # stops after cancellation is never abandoned: stopping is the
        # operation's own doing, however slowly it is scheduled.
        self.client.close()
        self.open_client(PATIENCE)

    def tearDown(self):
        # The probe owns the held load. Release it even when an assertion
        # fails so that closing the client can report the original failure.
        if (self.root / "holding").is_file():
            (self.root / "release").touch()
        try:
            self.client.close()
        finally:
            self.temp.cleanup()

    def assert_reusable(self):
        self.assertEqual(self.client.call("graded_inspect", handle=self.goal)["status"], "open")
        result = self.client.call("graded_experiment", branch=self.goal, method="intro; assumption")
        self.assertEqual(result["status"], "proved")

    def created(self, name, signals=0):
        deadline = time.monotonic() + PATIENCE
        marker = self.root / name
        while not marker.exists() or marker.stat().st_size < signals:
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)

    def spinning(self, operations=1):
        self.created("spinning", signals=operations)

    def status_until(self, predicate):
        deadline = time.monotonic() + PATIENCE
        while True:
            status = self.client.call("graded_status")
            if predicate(status):
                return status
            self.assertLess(time.monotonic(), deadline, status["operations"])
            time.sleep(0.01)

    def test_non_polling_operation_is_answered_at_its_limit(self):
        before = self.client.call("graded_status")["objects"]
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "spin", "seconds": 1}})
        self.assertTrue(result["isError"])
        self.assertEqual(result["structuredContent"]["code"], "research.timeout")
        # A handle it created before spinning is discarded.
        self.assertEqual(self.client.call("graded_status")["objects"], before)
        self.assert_reusable()

    def test_other_requests_are_served_while_an_operation_runs(self):
        before = self.client.call("graded_status")["objects"]
        spin = self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "spin", "seconds": 600}})
        self.spinning()
        self.assertEqual(self.client.request("ping", {}), {})
        self.assertEqual(self.client.call("graded_status")["activeOperations"], 1)
        self.assert_reusable()
        # A cancelled request receives no response. Ignoring its cancellation,
        # it is abandoned after its grace period, releasing its capacity and
        # the handle it created.
        self.client.send("notifications/cancelled", {"requestId": spin})
        status = self.status_until(lambda status: status["activeOperations"] == 0)
        self.assertEqual(status["abandonedOperations"], 1)
        self.assertEqual(status["objects"], before + 1)  # the proved branch
        self.assert_reusable()
        self.assertFalse(self.client.answered(spin))

    def test_operations_beyond_the_connections_share_wait_their_turn(self):
        # A lone connection may run every operation.
        spins = [self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "spin", "seconds": 600, "maxSteps": 5_000_000}}) for _ in range(4)]
        self.spinning(len(spins))
        self.status_until(lambda status: status["activeOperations"] == 4)
        queued = self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "intro; assumption"}})
        status = self.status_until(lambda status: status["queuedOperations"] == 1)
        self.assertEqual((status["operationCapacity"], status["connectionCapacity"]), (4, 4))
        self.assertEqual(status["stepCapacity"], 40_000_000)
        self.assertEqual(status["reservedSteps"], 20_000_000)
        self.assertEqual([(operation["state"], operation.get("position")) for operation in status["operations"]],
                         [("running", None)] * 4 + [("queued", 1)])
        self.assertEqual(len(status["workspaceOperations"]), 5)
        # Queueing raises pressure to at least high. CPU or memory load can
        # raise it to saturated.
        load = status["load"]
        self.assertIn(load["pressure"], ("high", "saturated"))
        self.assertEqual((load["activeOperations"], load["queuedOperations"]), (4, 1))
        self.assertTrue(any("1 operation waits for the 4 operation places, 1 of them this connection's" in advice
                            for advice in load["advice"]), load["advice"])
        # An abandoned operation still runs, so it keeps its place in the
        # connection's share, and the one waiting goes on waiting.
        self.client.send("notifications/cancelled", {"requestId": spins[0]})
        status = self.status_until(lambda status: status["abandonedOperations"] == 1)
        self.assertEqual((status["activeOperations"], status["queuedOperations"]), (3, 1))
        # A connection running nothing else is never shut out by its runaways.
        for spin in spins[1:]:
            self.client.send("notifications/cancelled", {"requestId": spin})
        result = self.client.next(lambda message: message.get("id") == queued)["result"]
        self.assertEqual(result["structuredContent"]["status"], "proved")

    def test_waiting_for_another_check_is_reported(self):
        self.be_patient()
        self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "hold", "seconds": 600}})
        self.created("holding")
        # Waiting makes a definition, so it is checked over Held; a theory
        # that only imports would be joined without awaiting Held's check.
        prepare = {"action": "prepare", "uri": (self.root / "Waiting.grd").as_uri(),
                   "text": "theory Waiting where\nimport Held\n\ndef marker : prop where marker = ⊤\n"}
        waiting = self.client.send_request("tools/call", {"name": "graded_commit", "arguments": dict(prepare, seconds=600)})
        status = self.status_until(self.waiting)
        self.assertEqual(self.waiting(status)[0]["tool"], "graded_commit")
        awaited = [theory for theory in self.waiting(status)[0]["progress"]["theories"] if theory["state"] == "awaiting"]
        self.assertEqual([(theory["theory"], theory["holder"], theory["for"]) for theory in awaited],
                         [("Held", "the probe", "the probe's check of Held")])
        self.assertEqual(self.waiting(status)[0]["waitingFor"], ["the probe's check of Held"])
        # The load counts the wait, and its advice names what is awaited.
        self.assertEqual(status["load"]["waitingOperations"], 1)
        self.assertTrue(any("1 operation is waiting for the probe's check of Held" in advice
                            for advice in status["load"]["advice"]), status["load"])
        self.assertEqual(status["theoryChecks"], [
            {"theory": "Held", "by": "the probe", "awaitedBy": 1, "awaited": True, "commands": 0},
        ])
        # A lone connection's further operation is admitted, and awaits the
        # same check for its whole limit, saying so.
        result = self.client.request("tools/call", {"name": "graded_commit", "arguments": dict(prepare, seconds=1)})
        self.assertEqual(result["structuredContent"]["code"], "research.timeout")
        self.assertIn("waiting for the probe's check of Held", result["structuredContent"]["error"])
        # A waiting load is woken to observe its cancellation.
        self.client.send("notifications/cancelled", {"requestId": waiting})
        status = self.status_until(lambda status: status["activeOperations"] == 1)
        self.assertEqual(status["abandonedOperations"], 0)
        (self.root / "release").touch()
        self.status_until(lambda status: status["activeOperations"] == 0)

    def test_a_long_operation_reports_progress(self):
        # The client is told every few seconds that a call it awaits is
        # alive, under the progress token it gave, with what it is doing.
        holder = self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "hold", "seconds": 600}, "_meta": {"progressToken": "held"}})
        self.created("holding")
        progress = self.client.next(lambda message: message.get("method") == "notifications/progress")
        self.assertEqual(progress["params"]["progressToken"], "held")
        self.assertIn("graded_experiment", progress["params"]["message"])
        self.assertIn("of 600 s", progress["params"]["message"])
        (self.root / "release").touch()
        self.client.next(lambda message: message.get("id") == holder)
        # The calls that gave no token were sent none.
        self.assertFalse(any(message.get("method") == "notifications/progress"
                             and message["params"]["progressToken"] != "held" for message in self.client.seen))

    def waiting(self, status):
        # Operations waiting on another request's work, not merely for a
        # free processor.
        return [operation for operation in status["operations"]
                if any(theory["state"] == "awaiting"
                       for theory in (operation.get("progress") or {}).get("theories", []))]

    def test_cancellation_stops_a_cooperative_operation(self):
        self.be_patient()
        # Loading awaits the probe's check of Held, which lasts until
        # released: the operation never finishes on its own.
        holder = self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "hold", "seconds": 600}})
        self.created("holding")
        request = self.client.send_request("tools/call", {"name": "graded_context", "arguments": {
            "imports": ["Held"], "seconds": 600}})
        self.status_until(self.waiting)
        self.client.send("notifications/cancelled", {"requestId": request})
        status = self.status_until(lambda status: status["activeOperations"] == 1)
        self.assertEqual(status["abandonedOperations"], 0)
        self.assertFalse(self.client.answered(request))
        (self.root / "release").touch()
        self.client.next(lambda message: message.get("id") == holder)

    def test_a_result_nested_too_deep_to_send_fails_only_its_call(self):
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "deep"}})
        self.assertTrue(result["isError"])
        self.assertEqual(result["structuredContent"]["code"], "response.unencodable")
        self.assert_reusable()

    def test_a_result_too_long_to_send_is_cut_short_and_says_so(self):
        # The probe's result has a member of its own, which no tool declares.
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "huge"}})["structuredContent"]
        self.assertIn("truncated", result)
        self.assertLess(len(result["huge"]), 12 * 1024 * 1024)
        self.assert_reusable()

    def test_an_internal_fault_is_a_failed_tool_result(self):
        # A fault is the tool's, not the request's: it is a failed result with
        # a stable code and its description, never a JSON-RPC error.
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "fault"}})
        self.assertTrue(result["isError"])
        self.assertEqual(without_measures(result["structuredContent"]),
                         {"code": "internal.exception", "outcome": "defect", "error": "internal invariant violated: an injected fault"})
        self.assertEqual(json.loads(result["content"][0]["text"]), result["structuredContent"])
        self.assert_reusable()

    def test_a_fault_installing_a_batch_is_internal_not_a_refusal(self):
        # The probe faults as it installs Faulty.grd. The file installed
        # before it stays replaced and recorded; the fault is the call's
        # internal error, and the file it struck is left prepared, never
        # refused as though the file were at fault.
        edits = [{"uri": (self.root / name).as_uri(), "text": f"theory {name[:-4]} where\n\n"}
                 for name in ("Sound.grd", "Faulty.grd")]
        token = self.client.call("graded_commit", action="prepare", edits=edits)["token"]
        result = self.client.request("tools/call", {"name": "graded_apply", "arguments": {
            "token": token, "idempotencyKey": "faulty"}})
        self.assertTrue(result["isError"])
        self.assertEqual(without_measures(result["structuredContent"]), {"code": "internal.exception", "outcome": "defect", "error": "Not_found"})
        status = self.client.call("graded_commit", action="status", token=token)
        self.assertEqual([edit["status"] for edit in status["edits"]], ["applied", "prepared"])
        self.assertTrue((self.root / "Sound.grd").exists())
        self.assertFalse((self.root / "Faulty.grd").exists())
        self.assert_reusable()

    def test_an_exhausted_stack_fails_only_its_call(self):
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "overflow"}})
        self.assertTrue(result["isError"])
        self.assertEqual(without_measures(result["structuredContent"]), {
            "code": "resource.stack_exhausted", "outcome": "exhausted", "error": "the stack was exhausted: the input is nested too deeply"})
        self.assert_reusable()

    def test_running_out_of_memory_fails_only_its_call_and_job(self):
        # Out_of_memory in one operation must not end the server and every
        # session with it: the call fails alone, retryably, and so does a job.
        exhausted = {"code": "resource.memory_exhausted", "outcome": "exhausted", "retryable": True,
                     "error": "the process could not allocate the memory this work needed, "
                              "as when other work holds most of it"}
        result = self.client.request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "memory"}})
        self.assertTrue(result["isError"])
        self.assertEqual(without_measures(result["structuredContent"]), exhausted)
        job = self.client.call("graded_manage", action="submit", tool="graded_experiment",
                               arguments={"branch": self.goal, "method": "memory"})["job"]
        result = self.client.await_job(job)
        self.assertEqual((result["status"], without_measures(result["failure"])), ("failed", exhausted))
        self.client.call("graded_manage", action="release", handles=[job])
        self.assertIsNone(self.client.process.poll())
        self.assert_reusable()

    def test_an_internal_fault_fails_only_its_job(self):
        job = self.client.call("graded_manage", action="submit", tool="graded_experiment",
                               arguments={"branch": self.goal, "method": "fault"})["job"]
        result = self.client.await_job(job)
        self.assertEqual((result["status"], without_measures(result["failure"])),
                         ("failed", {"code": "internal.exception", "outcome": "defect", "error": "internal invariant violated: an injected fault"}))
        self.client.call("graded_manage", action="release", handles=[job])
        self.assert_reusable()

    def test_shutdown_is_not_held_up_by_a_non_polling_operation(self):
        self.client.send_request("tools/call", {"name": "graded_experiment", "arguments": {
            "branch": self.goal, "method": "spin", "seconds": 600}})
        self.spinning()
        self.client.close()


class PublicationCrashTests(unittest.TestCase):
    """A publication the server does not survive leaves an intent the next
    connection replays. The probe pauses an application at each boundary of
    installing a file and says which it reached, so the test can kill the
    server exactly there; the real server has no such hooks."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-publication-")
        self.root = pathlib.Path(self.temp.name).resolve()
        # A paused application is not a runaway operation, so it must not be
        # abandoned for being starved: the pause is the test's own doing.
        self.client = Client(self.root)

    def tearDown(self):
        self.client.close()
        self.temp.cleanup()

    def test_crash_at_publication_boundaries_is_settled_from_the_files(self):
        for phase in ("before", "installed", "removed"):
            name = "Crash" + phase.capitalize()
            path = self.root / (name + ".grd")
            text = "theory " + name + " where\n"
            if phase == "removed":
                path.write_text(text)
                edit = {"uri": path.as_uri(), "delete": {"baseDigest": hashlib.blake2b(
                    path.read_bytes(), digest_size=32).hexdigest()}}
            else:
                edit = {"uri": path.as_uri(), "text": text}
            prepared = self.client.call("graded_commit", action="prepare", checkDependants=False, **edit)
            (self.root / ("pause-" + phase)).touch()
            self.client.send_request("tools/call", {"name": "graded_apply", "arguments": {
                "token": prepared["token"], "idempotencyKey": name}})
            deadline = time.monotonic() + PATIENCE
            marker = self.root / ("reached-" + phase)
            while not marker.exists() and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue(marker.exists(), "application did not reach " + phase)
            self.client.process.kill()
            self.client.process.wait(timeout=PATIENCE)
            self.client.process.stdin.close()
            self.client.process.stdout.close()
            self.client.process.stderr.close()
            (self.root / ("pause-" + phase)).unlink()
            self.client = Client(self.root)
            self.assertEqual(path.exists(), phase == "installed")
            if phase == "before":
                # Nothing changed, so the key is free and the token unknown.
                replay = self.client.failure("graded_apply", token=prepared["token"], idempotencyKey=name)
                self.assertEqual(replay["code"], "handle.unknown")
            else:
                replay = self.client.call("graded_apply", token=prepared["token"], idempotencyKey=name)
                self.assertEqual((replay["status"], replay["replayed"]), ("applied", True))
                self.assertEqual(replay["edits"], [{"uri": path.as_uri(), "status": "applied"}])
                failure = self.client.failure("graded_apply", token=prepared["token"] + "other", idempotencyKey=name)
                self.assertEqual(failure["code"], "commit.key_conflict")

    def test_crash_during_batch_is_settled_as_partial(self):
        paths = [self.root / "CrashBatchA.grd", self.root / "CrashBatchB.grd"]
        edits = [{"uri": path.as_uri(), "text": "theory " + path.stem + " where\n"} for path in paths]
        prepared = self.client.call("graded_commit", action="prepare", checkDependants=False, edits=edits)
        (self.root / "pause-installed").touch()
        self.client.send_request("tools/call", {"name": "graded_apply", "arguments": {
            "token": prepared["token"], "idempotencyKey": "batch-crash"}})
        deadline = time.monotonic() + PATIENCE
        while not (self.root / "reached-installed").exists() and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue((self.root / "reached-installed").exists())
        self.client.process.kill()
        self.client.process.wait(timeout=PATIENCE)
        self.client.process.stdin.close()
        self.client.process.stdout.close()
        self.client.process.stderr.close()
        (self.root / "pause-installed").unlink()
        self.client = Client(self.root)
        self.assertEqual([path.exists() for path in paths], [True, False])
        replay = self.client.call("graded_apply", token=prepared["token"], idempotencyKey="batch-crash")
        self.assertEqual(replay["status"], "partial")
        self.assertEqual(replay["edits"], [{"uri": paths[0].as_uri(), "status": "applied"},
                                           {"uri": paths[1].as_uri(), "status": "not_applied"}])

def without_measures(failure):
    """A failure without the usage and load every failure reports, which must be there."""
    failure = dict(failure)
    assert set(failure.pop("usage")) == {"searchSteps", "theorySteps", "queuedMilliseconds", "elapsedMilliseconds"}, failure
    assert failure.pop("load")["pressure"] in {"low", "moderate", "high", "saturated"}, failure
    return failure


if __name__ == "__main__":
    unittest.main()
