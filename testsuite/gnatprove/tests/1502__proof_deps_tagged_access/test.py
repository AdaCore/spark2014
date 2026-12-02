from test_support import prove_all

# Run separately so the rejected reproducer does not prevent the cycle check.
for unit in ("repro", "cycle_override_body_off"):
    print("=== " + unit + " ===")
    prove_all(opt=["-u", unit + ".adb"])
