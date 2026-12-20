"""Exercise a shared authority under concurrent editing and proof churn.

Run with the MCP and LSP executable paths, then --agents 14 --rounds 30,
or --rounds 0 --seconds 28800 for an eight-hour run. Each client owns its
handles and source file. Samples follow explicit collection, distinguishing
live memory from allocator capacity without measuring another process's RSS.
"""
import argparse
import concurrent.futures
import json
import pathlib
import tempfile
import time

from dogfood import Client


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--agents", type=int, default=14)
    parser.add_argument("--rounds", type=int, default=200)
    parser.add_argument("--seconds", type=float, default=28800)
    args = parser.parse_args()
    if not 1 <= args.agents <= 16 or args.rounds < 0 or args.seconds <= 0:
        parser.error("agents must be 1..16, rounds nonnegative and seconds positive")
    with tempfile.TemporaryDirectory(prefix="graded-soak-") as directory:
        root = pathlib.Path(directory)
        editor = Client(root, lsp=True)
        clients = []
        try:
            clients = [Client(root) for _ in range(args.agents)]
            for client in clients:
                if client.call("graded_status")["engine"] != "editor":
                    raise AssertionError("all clients must share the editor authority")
            started = time.monotonic()
            samples = []
            heaps = []
            count = 0

            def churn(index):
                client = clients[index]
                name = f"Lane{index}"
                text = f"// Revision {count}\ntheory {name} where\n" + "".join(
                    f"lemma fact{number}: shows ⊤ by truth\n" for number in range(20))
                prepared = client.call("graded_commit", uri=(root / f"{name}.grd").as_uri(),
                                       text=text, checkDependants=False)
                client.call("graded_apply", token=prepared["token"], idempotencyKey=f"{index}:{count}")
                context = client.call("graded_context", theory=name)["context"]
                branch = client.call("graded_formulate", context=context,
                                     declaration="lemma identity: shows p ⇒ p")["branch"]
                proved = client.call("graded_experiment", branch=branch, method="intro; assumption")
                if proved["status"] != "proved":
                    raise AssertionError("proof did not reconstruct")
                client.call("graded_manage", action="release", allExcept=[])

            with concurrent.futures.ThreadPoolExecutor(max_workers=args.agents) as pool:
                while (not args.rounds or count < args.rounds) and time.monotonic() - started < args.seconds:
                    list(pool.map(churn, range(args.agents)))
                    sample = clients[0].call("graded_manage", action="collect")
                    status = clients[0].call("graded_status")
                    if status["workspaceObjects"] or status["pendingHandleAttempts"]:
                        raise AssertionError("released work retained research handles")
                    cache = status["theoryCache"]
                    if cache["proposals"] > 64 or cache["failures"] > 64 or cache["hot"] > 8192:
                        raise AssertionError("owning theory caches exceeded their bound")
                    samples.append(sample["liveBytesAtLastGC"])
                    heaps.append(sample["majorHeapBytes"])
                    count += 1
                    print(json.dumps({"round": count, "agents": args.agents, "liveBytes": samples[-1],
                                      "majorHeapBytes": sample["majorHeapBytes"]}), flush=True)
            if len(samples) >= 8:
                baseline = max(samples[3:6])
                allowance = max(32 * 1024 * 1024, baseline // 4)
                if max(samples[-3:]) > baseline + allowance:
                    raise AssertionError("live memory did not plateau for the fixed working set")
                heap_baseline = max(heaps[3:6])
                if max(heaps[-3:]) > heap_baseline + max(64 * 1024 * 1024, heap_baseline // 2):
                    raise AssertionError("allocator capacity did not plateau for the fixed working set")
            print(json.dumps({"rounds": count, "agents": args.agents,
                              "elapsedSeconds": round(time.monotonic() - started, 2),
                              "firstLiveBytes": samples[0] if samples else None,
                              "lastLiveBytes": samples[-1] if samples else None,
                              "lastMajorHeapBytes": heaps[-1] if heaps else None}), flush=True)
        finally:
            for client in reversed(clients):
                client.close()
            editor.close()


if __name__ == "__main__":
    main()
