"""The Lean side of h1 that the driver trusts: a persistent Lean REPL, the
feedback on its replies, and the verdict on a working file. Both the driver
(run.py) and the tool server of a harness (harness.py) import it, and the
driver alone decides whether a problem is solved."""

import json
import os
import select
import signal
import subprocess
import time
from contextlib import ExitStack, suppress
from pathlib import Path

from ..agents.common import LEAN_PACKAGES_DIR
from ..lean.checker import sandboxed
from ..lean.safeverify import VerifierUnavailable, verify
from ..limits import LEAN
from ..utils.processes import guard_group, unguard

REPL = LEAN_PACKAGES_DIR / "REPL" / ".lake" / "build" / "bin" / "repl"
# Checks after which the REPL restarts, since it keeps every environment.
REPL_CHECKS = 200
REPLY_LIMIT = 6_000


def header_lines(text: str) -> int:
    """The number of leading lines that are imports, comments, or blank."""
    count = 0
    for number, line in enumerate(text.splitlines(), 1):
        if line.startswith("import "):
            count = number
        elif line.strip() and not line.startswith("--"):
            break
    return count


def split_header(text: str) -> tuple[str, str]:
    """The file's header and its body, in which the header's lines are blank
    so that positions in the body are positions in the file."""
    lines = text.splitlines(keepends=True)
    count = header_lines(text)
    return "".join(lines[:count]), "\n" * count + "".join(lines[count:])


def feedback(reply: dict) -> str:
    """The errors, warnings, and open goals of a REPL reply, and the error of
    a request that the REPL refused."""
    parts = [reply["message"]] if "message" in reply else []
    parts += [
        f"{m['severity']} at line {m['pos']['line']}, column "
        f"{m['pos']['column']}:\n{m['data']}"
        for m in reply.get("messages", [])
    ]
    parts += [
        f"open goal (sorry) at line {s['pos']['line']}:\n{s['goal']}"
        for s in reply.get("sorries", [])
    ]
    return "\n\n".join(parts) or "No errors and no open goals."


def complete(reply: dict) -> bool:
    return "message" not in reply and not reply.get("sorries") and not any(
        m["severity"] == "error" for m in reply.get("messages", [])
    )


class Repl:
    """A Lean REPL (github.com/leanprover-community/repl) under the sandbox,
    holding one of the machine's Lean slots while it runs. Each check
    elaborates a body in the environment after the header."""

    def __init__(self, project: Path, header: str):
        self.project, self.header = project, header
        self.process = self.guard = None
        self.checks = 0
        self.slot = ExitStack()

    def start(self, timeout: int) -> None:
        self.slot.enter_context(LEAN.slots(1))
        self.process = subprocess.Popen(
            sandboxed(["lake", "env", str(REPL)], self.project, execute=[REPL]),
            cwd=self.project,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
        # The REPL reads the end of its input only between requests, so a driver
        # killed during a long check would leave it running beside the next one.
        self.guard = guard_group(self.process.pid)
        self.checks = 0
        try:
            reply = self.send({"cmd": self.header}, timeout)
        except OSError as error:
            reply = {"message": str(error)}
        if "env" not in reply:
            self.stop()
            raise RuntimeError(f"the header does not elaborate:\n{feedback(reply)}")

    def stop(self) -> None:
        if self.guard:
            unguard(self.guard)
            self.guard = None
        if self.process:
            if self.process.poll() is None:
                os.killpg(self.process.pid, signal.SIGKILL)
            self.process.wait()
            with suppress(OSError):
                self.process.stdin.close()
            self.process.stdout.close()
        self.process = None
        self.slot.close()

    def send(self, request: dict, timeout: int) -> dict:
        """The reply to one request; the REPL ends each with a blank line."""
        self.process.stdin.write((json.dumps(request) + "\n\n").encode())
        self.process.stdin.flush()
        output, reply = self.process.stdout, b""
        deadline = time.monotonic() + timeout
        while not (reply.strip() and reply.endswith(b"\n\n")):
            left = deadline - time.monotonic()
            if left <= 0 or not select.select([output], [], [], left)[0]:
                self.stop()
                raise TimeoutError(f"Lean gave no answer within {timeout}s and was restarted.")
            chunk = os.read(output.fileno(), 1 << 16)
            if not chunk:
                self.stop()
                raise ConnectionError("Lean exited and was restarted.")
            reply += chunk
        try:
            return json.loads(reply)
        except json.JSONDecodeError:
            self.stop()
            raise ConnectionError(f"Lean answered out of protocol and was restarted:\n{reply[-500:]!r}") from None

    def check(self, body: str, timeout: int) -> dict:
        """Elaborate `body`; after a lost connection, once more in a new REPL."""
        for attempt in (1, 2):
            if self.process is None or self.checks >= REPL_CHECKS:
                self.stop()
                self.start(timeout)
            try:
                self.checks += 1
                return self.send({"cmd": body, "env": 0}, timeout)
            except ConnectionError:
                if attempt == 2:
                    raise


def judge(original: str, text: str, project: Path, config: dict) -> dict:
    """The verdict on `text`: its errors and goals in a REPL, then SafeVerify
    against `original`. A verdict that Lean or the verifier could not reach,
    since the statement's header did not elaborate or the checker ran out of
    memory, is `unavailable`."""
    repl = Repl(project, split_header(original)[0])
    verdict = {"accepted": False, "unavailable": False, "file": text}
    try:
        reply = repl.check(split_header(text)[1], config["file_timeout"])
    except OSError as error:  # a timeout or a crash on this file
        reply = {"message": str(error)}
    except RuntimeError as error:
        reply, verdict["unavailable"] = {"message": str(error)}, True
    finally:
        repl.stop()  # the checker needs the Lean slot
    verdict["reason"] = feedback(reply)
    if complete(reply):
        try:
            with LEAN.slots(1):
                verdict["accepted"], verdict["reason"] = verify(
                    original, text, project, config["release"], config["file_timeout"])  # fmt: skip
        except VerifierUnavailable as error:
            verdict["reason"], verdict["unavailable"] = str(error), True
    verdict["reason"] = verdict["reason"][-REPLY_LIMIT:]
    return verdict
