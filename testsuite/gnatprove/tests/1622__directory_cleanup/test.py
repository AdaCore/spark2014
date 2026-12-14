from contextlib import suppress
import os
from pathlib import Path
import signal
import subprocess


Path("lib").mkdir()
Path("proof").mkdir()

for blocker, directory in (
    ("proof/sessions", "proof/sessions"),
    ("ali", "ali/nested"),
):
    Path(blocker).touch()
    with subprocess.Popen(
        ["gnatprove", "-P", "test.gpr", "--mode=prove", "-q"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        start_new_session=True,
    ) as driver:
        semaphore = Path(f"/dev/shm/sem.why3server_{driver.pid}")
        try:
            # An orphaned why3server keeps the output pipe open
            output, _ = driver.communicate(timeout=20)
            assert driver.returncode == 1, output
            assert "when creating directory " in output and directory in output, output
            assert "gnatprove: error during flow analysis and proof" in output, output
            assert not list(Path("obj").rglob("obj_path.tmp")), output
            assert not list(Path("obj").rglob("why3server_*.sock")), output
            assert not semaphore.exists(), semaphore
        except subprocess.TimeoutExpired:
            with suppress(ProcessLookupError):
                os.killpg(driver.pid, signal.SIGKILL)
            raise AssertionError(
                f"why3server kept the output pipe open for {directory}"
            ) from None
        finally:
            semaphore.unlink(missing_ok=True)

    Path(blocker).unlink()
    print(f"Directory creation failure cleaned up for {directory}")
