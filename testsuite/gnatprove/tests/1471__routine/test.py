from pathlib import Path

from test_support import run_command

# Failure must preserve the actionable diagnostic, reports and exit status,
# without adding a second error based on the requested analysis mode.
for mode in ["check", "check_all", "flow", "prove", "all"]:
    for name in ["gnatprove.out", "gnatprove.sarif"]:
        Path("gnatprove", name).unlink(missing_ok=True)
    result = run_command(
        ["gnatprove", "-P", "test.gpr", "-q", f"--mode={mode}", "-u", "main.adb"]
    )
    assert result.status == 1, (mode, result.status, result.out)
    assert "main.adb:" in result.out and "error:" in result.out, result.out
    assert "gnatprove: error during" not in result.out, result.out
    assert Path("gnatprove/gnatprove.out").is_file(), mode
    assert Path("gnatprove/gnatprove.sarif").is_file(), mode

result = run_command(
    ["gnatprove", "-P", "test.gpr", "-q", "--mode=check", "-u", "good.adb"]
)
assert result.status == 0, result.out

print("Failure diagnostics, reports and exit status checked for all analysis modes")
