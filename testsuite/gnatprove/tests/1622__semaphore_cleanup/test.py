from contextlib import suppress
import os
from pathlib import Path
import signal
import subprocess

from test_support import generate_project_file, run_command

result = run_command(["gcc", "-shared", "-fPIC", "fault.c", "-o", "fault.so"])
assert result.status == 0, result.out
generate_project_file()

env = dict(os.environ, LC_ALL="C", LD_PRELOAD=str(Path("fault.so").resolve()))
with subprocess.Popen(
    ["gnatprove", "-P", "test.gpr", "--mode=prove", "-q"],
    env=env,
    stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT,
    text=True,
    start_new_session=True,
) as driver:
    # An orphaned why3server keeps the output pipe open after GNATprove exits.
    try:
        output, _ = driver.communicate(timeout=20)
    except subprocess.TimeoutExpired:
        with suppress(ProcessLookupError):
            os.killpg(driver.pid, signal.SIGKILL)
        raise AssertionError(
            "GNATprove or why3server kept the output pipe open"
        ) from None

assert driver.returncode == 1, output
assert "failed to create semaphore: Permission denied" in output, output
print("Semaphore creation failure cleaned up")
