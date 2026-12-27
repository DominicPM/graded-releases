"""A real MCP connection recovers from free-capacity and live-data pressure.

Only the fault-injecting test executable creates a fragmented heap; ordinary
context, proof, status and management requests use the production service.
"""
import pathlib
import tempfile
import unittest

from dogfood import Client


class MemoryRecoveryTests(unittest.TestCase):
    def test_fragmented_capacity_and_administrative_recovery(self):
        with tempfile.TemporaryDirectory(prefix="graded-memory-recovery-") as directory:
            client = Client(pathlib.Path(directory))
            try:
                context = client.call("graded_context")["context"]
                branch = client.call("graded_formulate", context=context,
                                     declaration="lemma identity: shows p ⇒ p")["branch"]
                # The probe's result has members of its own, which no tool declares.
                result = client.request("tools/call", {"name": "graded_experiment", "arguments": {
                    "branch": branch, "method": "fragment"}})["structuredContent"]
                self.assertGreater(result["heapBytes"], result["limitBytes"])
                self.assertLess(result["liveBytes"], result["limitBytes"] * 3 // 4)
                status = client.call("graded_status")
                self.assertRegex(status["ocamlVersion"], r"^\d+\.\d+")
                self.assertTrue(status["available"])
                self.assertFalse(status["memory"]["pressure"])
                self.assertGreater(status["memory"]["majorHeapBytes"], status["memory"]["budgetBytes"])
                self.assertEqual(client.call("graded_experiment", branch=branch,
                                             method="intro; assumption")["status"], "proved")

                job = client.call("graded_manage", action="submit", tool="graded_experiment",
                                  arguments={"branch": branch, "method": "intro; assumption"})["job"]
                self.assertEqual(client.await_job(job)["status"], "completed")
                failure = client.failure("graded_experiment", branch=branch, method="live-pressure")
                self.assertEqual(failure["code"], "request.resource_limit")
                status = client.call("graded_status")
                self.assertFalse(status["available"])
                self.assertTrue(status["memory"]["pressure"])
                self.assertGreaterEqual(status["memory"]["estimatedLiveBytes"], status["memory"]["budgetBytes"])
                # Bounded operations, applying among them since it may
                # recheck a stale token, are refused under pressure; other
                # tools meet the heap guard.
                self.assertEqual(client.failure("graded_context")["code"], "resource.memory_pressure")
                self.assertEqual(client.failure("graded_apply", token="absent", idempotencyKey="absent")["code"],
                                 "resource.memory_pressure")
                self.assertEqual(client.failure("graded_manage", action="submit", tool="graded_context",
                                                arguments={})["code"], "request.resource_limit")
                client.call("graded_manage", action="poll", handle=job)
                client.call("graded_manage", action="cancel", handle=job)
                self.assertIn(context, client.call("graded_manage", action="release", handles=[context])["released"])
                client.call("graded_manage", action="collect")
                self.assertTrue(client.call("graded_status")["available"])
                fresh = client.call("graded_context")["context"]
                goal = client.call("graded_formulate", context=fresh,
                                   declaration="lemma recovered: shows p ⇒ p")["branch"]
                self.assertEqual(client.call("graded_experiment", branch=goal,
                                             method="intro; assumption")["status"], "proved")
            finally:
                client.close()


if __name__ == "__main__":
    unittest.main()
