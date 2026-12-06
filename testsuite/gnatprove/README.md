# Contents

This directory contains the testsuite for SPARK 2014.

# Requirements

Python >= 3.7
e3-testsuite via `pip install` or from
[github](https://github.com/AdaCore/e3-testsuite).

# Running the testsuite

Simply run
```
./run-tests
```

You can add the `--help` switch to see other options.

`--shared-config` generates one native Ada configuration project at startup
and passes it to GNATprove for the default proof and flow drivers when they
generate a standalone `test.gpr`. Tests that supply their own project or
project configuration options, use SPARKlib, or have a dedicated driver keep
their usual configuration.

# Test structure

Each subdirectory of `tests` is a separate testcase, the directory name is
equal to the test name.

By default, a test just contains Ada sources and an expected output in the
`test.out` file. In this case, the test driver runs the python function
`prove_all()`, or `do_flow()` if the test directory name contains the `__flow`
substring. Both functions are defined in the helper library in
`lib/python/test_support.py`.  Arguments to this call can be provided via a
`test.yaml` file in the test directory, in the following form:

```
prove_all:
  steps: 100
  prover: ["cvc4"]
  ...
```

The term `prove_all` above must be replaced by `do_flow` in the case of a test
that contains `__flow`. The keys are identical to the named parameters of the
corresponding python functions, see those functions for more information.

This default behavior can be overridden by placing a `test.py` file in the test
directory. In that case the test simply runs that test.py file.
`prove_all/do_flow` entries in the .yaml file are ignored in this case.

The `test.yaml` file can contain a field `large` like this:

```
large: True
```

If set to true, the test is considered "large" and is skipped by default,
unless the `large` discriminant is provided. If omitted, `large` is assumed to
be `False`.

Another field is the `timeout` field:
```
timeout: 1500
```
This directive replaces the default timeout of 300s (5 minutes) for this test.

Tests with the prefix `ug__` are part of the special SPARK UG testsuite and are
executed via the `UGTestDriver`. They run a fixed `gnatprove` command, ignoring
`test.py` and the `prove_all/do_flow` entries in `test.yaml`. However, they
support a `timeout` and/or `steps` entry in `test.yaml` to override the default
whole-process timeout and/or the default number of prover steps, respectively.
The driver sets a `--timeout=30` in the gnatprove `command` to limit the time
of individual proof attempts. The latter is separate from the whole-process
timeout. See `UGTestDriver` in `lib/python/spark_drivers.py` for details.

Tests whose names contain `__rac` use `RACTestDriver` to compare compiled
execution with the one of the RAC interpreter. It is possible to configure the
timeout of the different phases (compilation, execution of the compiled
program, and GNATprove execution) of these tests by specifying a `timeout`
entry in `test.yaml`. The setting applies to each of those phases separately.

# Replay tests:

Replay tests are tests that store session or manifist files and use these to
replay proof results during a normal testsuite run. The goal is to make testing
faster. The script `update-session-test` helps to regenerate a session or
manifest. There are two ways to transform a test into replay test:

## Using yaml

Add `replay: session` at the top-level of the yaml file (or `replay: manifest`
to replay from the proof manifest directory instead of the why3 sessions). The
regular `prove_all` entry is used to replay the test. A separate top-level entry
`session_opt` can be used to provide additional options for the session
generation. If you do not want `update-session-test` to delete the session
before starting, set `contains_manual_proof` to True at top-level.

## Using test.py

You need to add these things to the test.py:
- a global variable `contains_manual_proof`, usually set to false (see above
  for the semantics)
- a function `replay` which usually calls `prove_all` with appropriate
  arguments for session generation
- make it so that the "normal" test code (usually a `prove_all` call with
  `replay` set to `"session"`) is only run if the script is the main program,
  e.g.
using
```
if __name__ == "__main__":
```

## Common requirements for replay tests

Sessions should be stored in a proof dir that's generally called "proof". This
also usually requires adding a project file (if not already present) with the
`Proof_Dir` directive. The sessions (xml files) should be committed to git.
The typical manifest folder is "proof/manifest", and should also be committed
to git. Only one of session or manifest should be committed.

# Benchmarking

A separate testsuite called "sparkbench" is run for the tests listed in
`MANIFEST.bench`. The scripts for this testsuite are in the `bench`
subdirectory. There is also a `bench` target in the main Makefile. The scripts
generate, for each prover, all VCs for each test, then run each prover on all
of its VCs.
For each test, the file `bench.yaml` constitutes the baseline for this test.
The file contains entries of the form:
```
prover_name: percentage
```
The test is considered passed if for each prover, the actual percentage of
proved VCs for this test is at least as high as the percentage in this file. If
no percentage is given, or the `bench.yaml` file is absent, 100% is assumed to
be the baseline.
